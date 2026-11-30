-- Prove2me | solution 1 for OpenProblems.QEDE005.lambda1_U_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-29T16:49:31.498888+00:00
-- url     : https://prove2.me/submissions/a03f577d-1151-49fa-b6fd-051e3754fd75

import Mathlib
import Definitions.hex_c0.hex_15.Def_QED_E005

set_option maxHeartbeats 4000000
set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped Topology Interval

namespace OpenProblems.QEDE005

/-! ## 1D sharp Poincare (Wirtinger) inequality -/

private lemma eq_zero_of_notMem_Ioo {f : ℝ → ℝ} (hsupp : tsupport f ⊆ Set.Ioo (-1) 1)
    {x : ℝ} (hx : x ∉ Set.Ioo (-1) 1) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))

private lemma deriv_eq_zero_of_notMem_Ioo {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : tsupport f ⊆ Set.Ioo (-1) 1) {x : ℝ} (hx : x ∉ Set.Ioo (-1) 1) :
    deriv f x = 0 := by
  have hclosed : IsClosed (tsupport f) := isClosed_tsupport f
  have hmem : (tsupport f)ᶜ ∈ 𝓝 x :=
    hclosed.isOpen_compl.mem_nhds (fun h => hx (hsupp h))
  have heq : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hmem] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [heq.deriv_eq]
  simp

private lemma hasDerivAt_diff_refl (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (fun y => f y - f (2 - y)) (deriv f x + deriv f (2 - x)) x := by
  have hF : ∀ z, HasDerivAt f (deriv f z) z := by
    intro z
    exact (hf.differentiable (by norm_num : (1:WithTop ℕ∞) ≠ 0) |>.differentiableAt |>.hasDerivAt)
  have h1 : HasDerivAt f (deriv f x) x := hF x
  have h2 : HasDerivAt (fun y => f (2 - y)) (-(deriv f (2 - x))) x :=
    (hF (2 - x)).comp_const_sub 2 x
  have h := h1.sub h2
  rw [sub_neg_eq_add] at h
  change HasDerivAt (f - fun y => f (2 - y)) (deriv f x + deriv f (2 - x)) x at h ⊢
  exact h

private lemma hasDerivAt_complex_G (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (fun y => ((f y - f (2 - y) : ℝ) : ℂ))
      (((deriv f x + deriv f (2 - x) : ℝ)) : ℂ) x := by
  have hreal := hasDerivAt_diff_refl f hf x
  exact hreal.ofReal_comp

/-! ### Fourier/Parseval core -/

private lemma fourier_poincare (G G' : ℝ → ℂ) (hab : (-1:ℝ) < 3)
    (hderiv : ∀ x, HasDerivAt G (G' x) x)
    (hGcont : Continuous G) (hG'cont : Continuous G')
    (hGend : G 3 = G (-1))
    (hGmem : MemLp G 2 (volume.restrict (Set.Ioc (-1) 3)))
    (hG'mem : MemLp G' 2 (volume.restrict (Set.Ioc (-1) 3)))
    (hG0 : ∫ x in (-1)..3, G x = 0) :
    ∫ x in (-1)..3, ‖G x‖^2 ≤ (4 / Real.pi^2) * ∫ x in (-1)..3, ‖G' x‖^2 := by
  have hPG := hasSum_sq_fourierCoeffOn hab hGmem
  have hPG' := hasSum_sq_fourierCoeffOn hab hG'mem
  have hcoeff : ∀ n : ℤ, n ≠ 0 → fourierCoeffOn hab G' n =
      (2 * Real.pi * Complex.I * n / 4) * fourierCoeffOn hab G n := by
    intro n hn
    have h := fourierCoeffOn_of_hasDerivAt hab (f := G) (f' := G') hn
      (fun x _ => hderiv x) (hG'cont.intervalIntegrable (-1) 3)
    rw [hGend, sub_self, mul_zero, zero_sub] at h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [h]
    field_simp
    push_cast
    ring
  have hc0 : fourierCoeffOn hab G 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [hG0]
    simp
  have hc0' : fourierCoeffOn hab G' 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul]
    have hint : ∫ x in (-1)..3, G' x = G 3 - G (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hderiv x) (hG'cont.intervalIntegrable (-1) 3)
    rw [hint, hGend, sub_self]
    simp
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn hab G n‖ ^ 2 ≤
      (4 / Real.pi^2) * ‖fourierCoeffOn hab G' n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hc0, hc0']
    · have h := hcoeff n hn
      have hnorm : ‖(2 * Real.pi * Complex.I * (n:ℂ) / 4)‖ = Real.pi * |(n:ℝ)| / 2 := by
        rw [show (2 * Real.pi * Complex.I * (n:ℂ) / 4) =
          ((Real.pi * (n:ℝ) / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
        norm_num
      have hn1 : (1:ℝ) ≤ |(n:ℝ)| := by
        have : (1:ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast this
      have hge : (Real.pi / 2) * ‖fourierCoeffOn hab G n‖ ≤ ‖fourierCoeffOn hab G' n‖ := by
        rw [h, norm_mul, hnorm]
        have hle : Real.pi / 2 ≤ Real.pi * |(n:ℝ)| / 2 := by nlinarith [Real.pi_pos]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have hsq : (Real.pi / 2)^2 * ‖fourierCoeffOn hab G n‖^2 ≤ ‖fourierCoeffOn hab G' n‖^2 := by
        have h1 : 0 ≤ (Real.pi / 2) * ‖fourierCoeffOn hab G n‖ := by positivity
        have h2 : 0 ≤ ‖fourierCoeffOn hab G' n‖ := norm_nonneg _
        nlinarith [sq_nonneg ((Real.pi / 2) * ‖fourierCoeffOn hab G n‖ - ‖fourierCoeffOn hab G' n‖)]
      have hp2 : 0 < Real.pi^2 := by positivity
      have hpi4 : (Real.pi / 2)^2 = Real.pi^2 / 4 := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hp2]
      nlinarith [hsq, hpi4]
  have hle : ∑' n : ℤ, ‖fourierCoeffOn hab G n‖ ^ 2 ≤
      (4 / Real.pi^2) * ∑' n : ℤ, ‖fourierCoeffOn hab G' n‖ ^ 2 := by
    have h := Summable.tsum_le_tsum hterm hPG.summable (hPG'.summable.mul_left _)
    simpa only [tsum_mul_left] using h
  have hGtsum : ∑' n : ℤ, ‖fourierCoeffOn hab G n‖ ^ 2 =
      (1/4) * ∫ x in (-1)..3, ‖G x‖^2 := by
    rw [hPG.tsum_eq]
    norm_num [smul_eq_mul]
  have hG'tsum : ∑' n : ℤ, ‖fourierCoeffOn hab G' n‖ ^ 2 =
      (1/4) * ∫ x in (-1)..3, ‖G' x‖^2 := by
    rw [hPG'.tsum_eq]
    norm_num [smul_eq_mul]
  rw [hGtsum, hG'tsum] at hle
  have hp2 : 0 < Real.pi^2 := by positivity
  nlinarith [hle, hp2]

/-! ### The 1D inequality -/

lemma wirtinger_one_dim (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hsupp : tsupport f ⊆ Set.Ioo (-1) 1) :
    (Real.pi^2/4) * (∫ x, (f x)^2) ≤ ∫ x, (deriv f x)^2 := by
  let G : ℝ → ℂ := fun x => ((f x - f (2 - x) : ℝ) : ℂ)
  let G' : ℝ → ℂ := fun x => ((deriv f x + deriv f (2 - x) : ℝ) : ℂ)
  have hcontG : Continuous G := by
    apply Complex.continuous_ofReal.comp
    exact hf.continuous.sub (hf.continuous.comp (continuous_const.sub continuous_id))
  have hcontG' : Continuous G' := by
    apply Complex.continuous_ofReal.comp
    exact (hf.continuous_deriv (by norm_num : (1:WithTop ℕ∞) ≤ 1)).add
      ((hf.continuous_deriv (by norm_num : (1:WithTop ℕ∞) ≤ 1)).comp
        (continuous_const.sub continuous_id))
  have hderiv : ∀ x, HasDerivAt G (G' x) x := fun x => hasDerivAt_complex_G f hf x
  have hsuppG : HasCompactSupport G := by
    apply HasCompactSupport.intro (K := Set.Icc (-1) 3) isCompact_Icc
    intro x hx
    have hx' : x < -1 ∨ 3 < x := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      tauto
    have h1 : f x = 0 := by
      apply eq_zero_of_notMem_Ioo hsupp
      rcases hx' with h | h
      · exact fun hh => by linarith [hh.1]
      · exact fun hh => by linarith [hh.2]
    have h2 : f (2 - x) = 0 := by
      apply eq_zero_of_notMem_Ioo hsupp
      rcases hx' with h | h
      · exact fun hh => by linarith [hh.2]
      · exact fun hh => by linarith [hh.1]
    simp [G, h1, h2]
  have hsuppG' : HasCompactSupport G' := by
    apply HasCompactSupport.intro (K := Set.Icc (-1) 3) isCompact_Icc
    intro x hx
    have hx' : x < -1 ∨ 3 < x := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      tauto
    have h1 : deriv f x = 0 := by
      apply deriv_eq_zero_of_notMem_Ioo hf hsupp
      rcases hx' with h | h
      · exact fun hh => by linarith [hh.1]
      · exact fun hh => by linarith [hh.2]
    have h2 : deriv f (2 - x) = 0 := by
      apply deriv_eq_zero_of_notMem_Ioo hf hsupp
      rcases hx' with h | h
      · exact fun hh => by linarith [hh.2]
      · exact fun hh => by linarith [hh.1]
    simp [G', h1, h2]
  have hGmem : MemLp G 2 (volume.restrict (Set.Ioc (-1) 3)) :=
    (hcontG.memLp_of_hasCompactSupport (μ := volume) hsuppG).restrict _
  have hG'mem : MemLp G' 2 (volume.restrict (Set.Ioc (-1) 3)) :=
    (hcontG'.memLp_of_hasCompactSupport (μ := volume) hsuppG').restrict _
  have hGend : G 3 = G (-1) := by
    have h3 : f 3 = 0 := eq_zero_of_notMem_Ioo hsupp (by norm_num)
    have hm1 : f (-1) = 0 := eq_zero_of_notMem_Ioo hsupp (by norm_num)
    have h31 : f (2 - 3) = 0 := by rw [show (2:ℝ) - 3 = -1 by norm_num]; exact hm1
    have hm11 : f (2 - (-1)) = 0 := by rw [show (2:ℝ) - (-1) = 3 by norm_num]; exact h3
    change ((f 3 - f (2 - 3) : ℝ) : ℂ) = ((f (-1) - f (2 - (-1)) : ℝ) : ℂ)
    rw [h3, hm1, h31, hm11]
  have hG0 : ∫ x in (-1)..3, G x = 0 := by
    have hc1 : Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hf.continuous
    have hc2 : Continuous (fun x => (f (2 - x) : ℂ)) :=
      Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_const.sub continuous_id))
    have hsplit : ∫ x in (-1)..3, G x =
        ∫ x in (-1)..3, ((f x : ℂ) - (f (2 - x) : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp [G, Complex.ofReal_sub]
    rw [hsplit, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have h1 : ∫ x in (-1)..3, (f x : ℂ) = ∫ x in (-1)..1, (f x : ℂ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc1.intervalIntegrable (-1) 1) (hc1.intervalIntegrable 1 3)]
      have hz : ∫ x in (1:ℝ)..3, (f x : ℂ) = 0 := by
        calc ∫ x in (1:ℝ)..3, (f x : ℂ) = ∫ x in (1:ℝ)..3, (0:ℂ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              have hxI : x ∉ Set.Ioo (-1) 1 := by
                simp only [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 3), Set.mem_Icc] at hx
                exact fun h => by linarith [h.2, hx.1]
              simp [eq_zero_of_notMem_Ioo hsupp hxI]
          _ = 0 := by simp
      rw [hz, add_zero]
    have h2 : ∫ x in (-1)..3, (f (2 - x) : ℂ) = ∫ x in (-1)..1, (f x : ℂ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => (f x : ℂ)) 2]
      norm_num
      exact h1
    rw [h1, h2, sub_self]
  have hIntG : ∫ x in (-1)..3, ‖G x‖^2 = 2 * ∫ x, (f x)^2 := by
    have hcongr : ∫ x in (-1)..3, ‖G x‖^2 =
        ∫ x in (-1)..3, (f x - f (2 - x))^2 := by
      apply intervalIntegral.integral_congr
      intro x _
      change ‖G x‖^2 = (f x - f (2 - x))^2
      rw [show G x = ((f x - f (2 - x) : ℝ) : ℂ) by rfl]
      rw [Complex.sq_norm, Complex.normSq_ofReal]
      ring
    rw [hcongr]
    have hc : Continuous (fun x => (f x - f (2 - x))^2) := by
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 1) (hc.intervalIntegrable 1 3)]
    have hleft : ∫ x in (-1)..1, (f x - f (2 - x))^2 = ∫ x in (-1)..1, (f x)^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hxI : 2 - x ∉ Set.Ioo (-1) 1 := by
        simp only [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1), Set.mem_Icc] at hx
        exact fun h => by linarith [h.2, hx.2]
      simp [eq_zero_of_notMem_Ioo hsupp hxI]
    have hright : ∫ x in (1:ℝ)..3, (f x - f (2 - x))^2 = ∫ x in (-1)..1, (f x)^2 := by
      have hcongr2 : ∫ x in (1:ℝ)..3, (f x - f (2 - x))^2 =
          ∫ x in (1:ℝ)..3, (f (2 - x))^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxI : x ∉ Set.Ioo (-1) 1 := by
          simp only [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 3), Set.mem_Icc] at hx
          exact fun h => by linarith [h.2, hx.1]
        simp [eq_zero_of_notMem_Ioo hsupp hxI]
      rw [hcongr2, intervalIntegral.integral_comp_sub_left (fun x => (f x)^2) 2]
      norm_num
    rw [hleft, hright]
    have hfull : ∫ x in (-1)..1, (f x)^2 = ∫ x, (f x)^2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hxI : x ∉ Set.Ioo (-1) 1 := fun h => hx ⟨h.1, le_of_lt h.2⟩
        simp [eq_zero_of_notMem_Ioo hsupp hxI])
    rw [hfull]
    ring
  have hIntG' : ∫ x in (-1)..3, ‖G' x‖^2 = 2 * ∫ x, (deriv f x)^2 := by
    have hcongr : ∫ x in (-1)..3, ‖G' x‖^2 =
        ∫ x in (-1)..3, (deriv f x + deriv f (2 - x))^2 := by
      apply intervalIntegral.integral_congr
      intro x _
      change ‖G' x‖^2 = (deriv f x + deriv f (2 - x))^2
      rw [show G' x = ((deriv f x + deriv f (2 - x) : ℝ) : ℂ) by rfl]
      rw [Complex.sq_norm, Complex.normSq_ofReal]
      ring
    rw [hcongr]
    have hc : Continuous (fun x => (deriv f x + deriv f (2 - x))^2) := by
      have hd : Continuous (deriv f) := hf.continuous_deriv (by norm_num : (1:WithTop ℕ∞) ≤ 1)
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 1) (hc.intervalIntegrable 1 3)]
    have hleft : ∫ x in (-1)..1, (deriv f x + deriv f (2 - x))^2 =
        ∫ x in (-1)..1, (deriv f x)^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hxI : 2 - x ∉ Set.Ioo (-1) 1 := by
        simp only [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1), Set.mem_Icc] at hx
        exact fun h => by linarith [h.2, hx.2]
      simp [deriv_eq_zero_of_notMem_Ioo hf hsupp hxI]
    have hright : ∫ x in (1:ℝ)..3, (deriv f x + deriv f (2 - x))^2 =
        ∫ x in (-1)..1, (deriv f x)^2 := by
      have hcongr2 : ∫ x in (1:ℝ)..3, (deriv f x + deriv f (2 - x))^2 =
          ∫ x in (1:ℝ)..3, (deriv f (2 - x))^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxI : x ∉ Set.Ioo (-1) 1 := by
          simp only [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 3), Set.mem_Icc] at hx
          exact fun h => by linarith [h.2, hx.1]
        simp [deriv_eq_zero_of_notMem_Ioo hf hsupp hxI]
      rw [hcongr2, intervalIntegral.integral_comp_sub_left (fun x => (deriv f x)^2) 2]
      norm_num
    rw [hleft, hright]
    have hfull : ∫ x in (-1)..1, (deriv f x)^2 = ∫ x, (deriv f x)^2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hxI : x ∉ Set.Ioo (-1) 1 := fun h => hx ⟨h.1, le_of_lt h.2⟩
        simp [deriv_eq_zero_of_notMem_Ioo hf hsupp hxI])
    rw [hfull]
    ring
  have hmain : ∫ x in (-1)..3, ‖G x‖^2 ≤ (4 / Real.pi^2) * ∫ x in (-1)..3, ‖G' x‖^2 :=
    fourier_poincare G G' (by norm_num) hderiv hcontG hcontG' hGend hGmem hG'mem hG0
  rw [hIntG, hIntG'] at hmain
  have hp2 : 0 < Real.pi^2 := by positivity
  have hmain' : 2 * (∫ x, (f x)^2) * Real.pi^2 ≤ 4 * (2 * ∫ x, (deriv f x)^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp2] at hmain
    exact hmain
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  nlinarith [hmain']

/-! ## 2D Poincare inequality on the square (product form) -/

private lemma fderiv_eq_zero_of_notMem_tsupport {ψ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∉ tsupport ψ) : fderiv ℝ ψ p = 0 := by
  have heq : ψ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
  rw [heq.fderiv_eq]
  simp

private lemma hasCompactSupport_of_tsupport_subset_square {ψ : ℝ × ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1) : HasCompactSupport ψ := by
  apply HasCompactSupport.intro (K := Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1)
    (isCompact_Icc.prod isCompact_Icc)
  intro p hp
  have hp' : p.1 ∉ Set.Ioo (-1:ℝ) 1 ∨ p.2 ∉ Set.Ioo (-1:ℝ) 1 := by
    by_contra h
    push Not at h
    exact hp ⟨⟨le_of_lt h.1.1, le_of_lt h.1.2⟩, ⟨le_of_lt h.2.1, le_of_lt h.2.2⟩⟩
  rcases hp' with h1 | h2
  · exact image_eq_zero_of_notMem_tsupport (fun hmem => h1 (hsupp hmem).1)
  · exact image_eq_zero_of_notMem_tsupport (fun hmem => h2 (hsupp hmem).2)

private lemma slice_tsupport_subset {ψ : ℝ × ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1) (b : ℝ) :
    tsupport (fun a => ψ (a, b)) ⊆ Set.Ioo (-1) 1 := by
  have hcomp : HasCompactSupport ψ := hasCompactSupport_of_tsupport_subset_square hsupp
  intro a ha
  have hsub : Function.support (fun a => ψ (a, b)) ⊆ Prod.fst '' tsupport ψ := by
    intro a ha
    exact ⟨(a, b), subset_tsupport ψ (by simpa [Function.mem_support] using ha), rfl⟩
  have hcompact : IsCompact (Prod.fst '' tsupport ψ) := hcomp.isCompact.image continuous_fst
  have hcl : tsupport (fun a => ψ (a, b)) ⊆ Prod.fst '' tsupport ψ := by
    rw [← hcompact.isClosed.closure_eq]
    exact closure_mono hsub
  rcases hcl ha with ⟨q, hq, hqa⟩
  rw [← hqa]
  exact (hsupp hq).1

private lemma slice_tsupport_subset_snd {ψ : ℝ × ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1) (a : ℝ) :
    tsupport (fun b => ψ (a, b)) ⊆ Set.Ioo (-1) 1 := by
  have hcomp : HasCompactSupport ψ := hasCompactSupport_of_tsupport_subset_square hsupp
  intro b hb
  have hsub : Function.support (fun b => ψ (a, b)) ⊆ Prod.snd '' tsupport ψ := by
    intro b hb
    exact ⟨(a, b), subset_tsupport ψ (by simpa [Function.mem_support] using hb), rfl⟩
  have hcompact : IsCompact (Prod.snd '' tsupport ψ) := hcomp.isCompact.image continuous_snd
  have hcl : tsupport (fun b => ψ (a, b)) ⊆ Prod.snd '' tsupport ψ := by
    rw [← hcompact.isClosed.closure_eq]
    exact closure_mono hsub
  rcases hcl hb with ⟨q, hq, hqb⟩
  rw [← hqb]
  exact (hsupp hq).2

private lemma hasDerivAt_slice_fst (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (a b : ℝ) :
    HasDerivAt (fun t => ψ (t, b)) (fderiv ℝ ψ (a, b) (1, 0)) a := by
  have hinner : HasDerivAt (fun t : ℝ => (t, b)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  have hd : DifferentiableAt ℝ ψ (a, b) :=
    hψ.differentiable (by norm_num : (1:WithTop ℕ∞) ≠ 0) |>.differentiableAt
  exact hd.hasFDerivAt.comp_hasDerivAt a hinner

private lemma hasDerivAt_slice_snd (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (a b : ℝ) :
    HasDerivAt (fun t => ψ (a, t)) (fderiv ℝ ψ (a, b) (0, 1)) b := by
  have hinner : HasDerivAt (fun t : ℝ => (a, t)) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have hd : DifferentiableAt ℝ ψ (a, b) :=
    hψ.differentiable (by norm_num : (1:WithTop ℕ∞) ≠ 0) |>.differentiableAt
  exact hd.hasFDerivAt.comp_hasDerivAt b hinner


lemma poincare_prod (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hsupp : tsupport ψ ⊆ Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1) :
    (Real.pi^2/2) * ∫ p : ℝ × ℝ, (ψ p)^2 ≤
      ∫ p : ℝ × ℝ, ((deriv (fun t => ψ (t, p.2)) p.1)^2 + (deriv (fun t => ψ (p.1, t)) p.2)^2) := by
  have hψcomp : HasCompactSupport ψ := hasCompactSupport_of_tsupport_subset_square hsupp
  have hfirst : (Real.pi^2/4) * ∫ p : ℝ × ℝ, (ψ p)^2 ≤
      ∫ p : ℝ × ℝ, (deriv (fun t => ψ (t, p.2)) p.1)^2 := by
    have hineq : ∀ b, (Real.pi^2/4) * ∫ a, (ψ (a,b))^2 ≤
        ∫ a, (deriv (fun t => ψ (t,b)) a)^2 := by
      intro b
      exact wirtinger_one_dim (fun a => ψ (a,b))
        (hψ.comp (contDiff_id.prodMk contDiff_const)) (slice_tsupport_subset hsupp b)
    let F : ℝ × ℝ → ℝ := fun p => (ψ p)^2
    let G : ℝ × ℝ → ℝ := fun p => (deriv (fun t => ψ (t, p.2)) p.1)^2
    have hFcont : Continuous F := hψ.continuous.pow 2
    have hFcomp : HasCompactSupport F := by
      apply HasCompactSupport.intro hψcomp.isCompact
      intro p hp
      simp [F, image_eq_zero_of_notMem_tsupport hp]
    have hFint : Integrable F (volume.prod volume) :=
      hFcont.integrable_of_hasCompactSupport hFcomp
    have hGcont : Continuous G := by
      have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p) :=
        hψ.continuous_fderiv (by norm_num : (1:WithTop ℕ∞) ≠ 0)
      have h1c : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p (1, 0)) :=
        hfd.clm_apply continuous_const
      have heq : G = fun p : ℝ × ℝ => (fderiv ℝ ψ p (1, 0))^2 := by
        funext p
        simp only [G]
        rw [(hasDerivAt_slice_fst ψ hψ p.1 p.2).deriv]
      rw [heq]
      exact h1c.pow 2
    have hGcomp : HasCompactSupport G := by
      apply HasCompactSupport.intro hψcomp.isCompact
      intro p hp
      have hfd0 : fderiv ℝ ψ p = 0 := fderiv_eq_zero_of_notMem_tsupport hp
      simp [G, (hasDerivAt_slice_fst ψ hψ p.1 p.2).deriv, hfd0]
    have hGint : Integrable G (volume.prod volume) :=
      hGcont.integrable_of_hasCompactSupport hGcomp
    have hFleft : Integrable (fun b => ∫ a, (ψ (a,b))^2) volume := by
      simpa [F] using hFint.integral_prod_right
    have hGleft : Integrable (fun b => ∫ a, (deriv (fun t => ψ (t,b)) a)^2) volume := by
      simpa [G] using hGint.integral_prod_right
    have hmono : ∫ b, (Real.pi^2/4) * (∫ a, (ψ (a,b))^2) ≤
        ∫ b, ∫ a, (deriv (fun t => ψ (t,b)) a)^2 := by
      apply integral_mono (hFleft.const_mul _) hGleft
      intro b
      exact hineq b
    rw [integral_const_mul] at hmono
    have hFiter : ∫ b, ∫ a, (ψ (a,b))^2 = ∫ p : ℝ × ℝ, (ψ p)^2 :=
      (integral_prod_symm F hFint).symm
    have hGiter : ∫ b, ∫ a, (deriv (fun t => ψ (t,b)) a)^2 =
        ∫ p : ℝ × ℝ, (deriv (fun t => ψ (t, p.2)) p.1)^2 :=
      (integral_prod_symm G hGint).symm
    rw [hFiter, hGiter] at hmono
    exact hmono
  have hsecond : (Real.pi^2/4) * ∫ p : ℝ × ℝ, (ψ p)^2 ≤
      ∫ p : ℝ × ℝ, (deriv (fun t => ψ (p.1, t)) p.2)^2 := by
    have hineq : ∀ a, (Real.pi^2/4) * ∫ b, (ψ (a,b))^2 ≤
        ∫ b, (deriv (fun t => ψ (a,t)) b)^2 := by
      intro a
      exact wirtinger_one_dim (fun b => ψ (a,b))
        (hψ.comp (contDiff_const.prodMk contDiff_id)) (slice_tsupport_subset_snd hsupp a)
    let F : ℝ × ℝ → ℝ := fun p => (ψ p)^2
    let G : ℝ × ℝ → ℝ := fun p => (deriv (fun t => ψ (p.1, t)) p.2)^2
    have hFcont : Continuous F := hψ.continuous.pow 2
    have hFcomp : HasCompactSupport F := by
      apply HasCompactSupport.intro hψcomp.isCompact
      intro p hp
      simp [F, image_eq_zero_of_notMem_tsupport hp]
    have hFint : Integrable F (volume.prod volume) :=
      hFcont.integrable_of_hasCompactSupport hFcomp
    have hGcont : Continuous G := by
      have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p) :=
        hψ.continuous_fderiv (by norm_num : (1:WithTop ℕ∞) ≠ 0)
      have h1c : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p (0, 1)) :=
        hfd.clm_apply continuous_const
      have heq : G = fun p : ℝ × ℝ => (fderiv ℝ ψ p (0, 1))^2 := by
        funext p
        simp only [G]
        rw [(hasDerivAt_slice_snd ψ hψ p.1 p.2).deriv]
      rw [heq]
      exact h1c.pow 2
    have hGcomp : HasCompactSupport G := by
      apply HasCompactSupport.intro hψcomp.isCompact
      intro p hp
      have hfd0 : fderiv ℝ ψ p = 0 := fderiv_eq_zero_of_notMem_tsupport hp
      simp [G, (hasDerivAt_slice_snd ψ hψ p.1 p.2).deriv, hfd0]
    have hGint : Integrable G (volume.prod volume) :=
      hGcont.integrable_of_hasCompactSupport hGcomp
    have hFleft : Integrable (fun a => ∫ b, (ψ (a,b))^2) volume := by
      simpa [F] using hFint.integral_prod_left
    have hGleft : Integrable (fun a => ∫ b, (deriv (fun t => ψ (a,t)) b)^2) volume := by
      simpa [G] using hGint.integral_prod_left
    have hmono : ∫ a, (Real.pi^2/4) * (∫ b, (ψ (a,b))^2) ≤
        ∫ a, ∫ b, (deriv (fun t => ψ (a,t)) b)^2 := by
      apply integral_mono (hFleft.const_mul _) hGleft
      intro a
      exact hineq a
    rw [integral_const_mul] at hmono
    have hFiter : ∫ a, ∫ b, (ψ (a,b))^2 = ∫ p : ℝ × ℝ, (ψ p)^2 :=
      (integral_prod F hFint).symm
    have hGiter : ∫ a, ∫ b, (deriv (fun t => ψ (a,t)) b)^2 =
        ∫ p : ℝ × ℝ, (deriv (fun t => ψ (p.1, t)) p.2)^2 :=
      (integral_prod G hGint).symm
    rw [hFiter, hGiter] at hmono
    exact hmono
  have hInt : ∫ p : ℝ × ℝ, ((deriv (fun t => ψ (t, p.2)) p.1)^2 +
      (deriv (fun t => ψ (p.1, t)) p.2)^2) =
      (∫ p : ℝ × ℝ, (deriv (fun t => ψ (t, p.2)) p.1)^2) +
      ∫ p : ℝ × ℝ, (deriv (fun t => ψ (p.1, t)) p.2)^2 := by
    apply integral_add
    · have hG1cont : Continuous (fun p : ℝ × ℝ => (deriv (fun t => ψ (t, p.2)) p.1)^2) := by
        have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p) :=
          hψ.continuous_fderiv (by norm_num : (1:WithTop ℕ∞) ≠ 0)
        have h1c : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p (1, 0)) :=
          hfd.clm_apply continuous_const
        have heq : (fun p : ℝ × ℝ => (deriv (fun t => ψ (t, p.2)) p.1)^2) =
            fun p : ℝ × ℝ => (fderiv ℝ ψ p (1, 0))^2 := by
          funext p
          rw [(hasDerivAt_slice_fst ψ hψ p.1 p.2).deriv]
        rw [heq]
        exact h1c.pow 2
      have hG1comp : HasCompactSupport (fun p : ℝ × ℝ => (deriv (fun t => ψ (t, p.2)) p.1)^2) := by
        apply HasCompactSupport.intro hψcomp.isCompact
        intro p hp
        have hfd0 : fderiv ℝ ψ p = 0 := fderiv_eq_zero_of_notMem_tsupport hp
        simp [(hasDerivAt_slice_fst ψ hψ p.1 p.2).deriv, hfd0]
      exact hG1cont.integrable_of_hasCompactSupport hG1comp
    · have hG2cont : Continuous (fun p : ℝ × ℝ => (deriv (fun t => ψ (p.1, t)) p.2)^2) := by
        have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p) :=
          hψ.continuous_fderiv (by norm_num : (1:WithTop ℕ∞) ≠ 0)
        have h1c : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p (0, 1)) :=
          hfd.clm_apply continuous_const
        have heq : (fun p : ℝ × ℝ => (deriv (fun t => ψ (p.1, t)) p.2)^2) =
            fun p : ℝ × ℝ => (fderiv ℝ ψ p (0, 1))^2 := by
          funext p
          rw [(hasDerivAt_slice_snd ψ hψ p.1 p.2).deriv]
        rw [heq]
        exact h1c.pow 2
      have hG2comp : HasCompactSupport (fun p : ℝ × ℝ => (deriv (fun t => ψ (p.1, t)) p.2)^2) := by
        apply HasCompactSupport.intro hψcomp.isCompact
        intro p hp
        have hfd0 : fderiv ℝ ψ p = 0 := fderiv_eq_zero_of_notMem_tsupport hp
        simp [(hasDerivAt_slice_snd ψ hψ p.1 p.2).deriv, hfd0]
      exact hG2cont.integrable_of_hasCompactSupport hG2comp
  rw [hInt]
  linarith


/-! ## Transfer of the 2D Poincare inequality to `EuclideanSpace ℝ (Fin 2)` -/

/-- The canonical linear equivalence `ℝ × ℝ ≃ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toE : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

lemma toE_apply (a b : ℝ) : toE (a,b) = WithLp.toLp 2 ![a,b] := by
  simp [toE, ContinuousLinearEquiv.finTwoArrow_symm_apply]

lemma toE_one_zero : toE (1,0) = EuclideanSpace.single (0 : Fin 2) 1 := by
  rw [toE_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

lemma toE_zero_one : toE (0,1) = EuclideanSpace.single (1 : Fin 2) 1 := by
  rw [toE_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

lemma measurePreserving_toE : MeasurePreserving (⇑toE) volume volume := by
  have h1 : MeasurePreserving (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)).symm) volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (⇑(MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) volume volume := by
    simpa [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin 2)
  have h3 : (⇑toE) = (⇑(MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) ∘
      (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)).symm) := by
    funext p
    simp [toE, ContinuousLinearEquiv.finTwoArrow_symm_apply]
  rw [h3]
  exact h2.comp h1

lemma fderiv_toE (p : ℝ × ℝ) :
    fderiv ℝ (⇑toE) p = (toE : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  toE.fderiv

/-- The derivative of the slice `t ↦ φ (toE (t,b))` is the directional derivative
of `φ` along the first coordinate direction. -/
lemma hasDerivAt_comp_toE_fst (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (a b : ℝ) :
    HasDerivAt (fun t => φ (toE (t, b))) (fderiv ℝ φ (toE (a,b)) (toE (1,0))) a := by
  have hinner : HasDerivAt (fun t : ℝ => toE (t, b)) (toE (1,0)) a := by
    have h : HasDerivAt (fun t : ℝ => (t, b)) (1,0) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    have h' := toE.hasFDerivAt.comp_hasDerivAt a h
    change HasDerivAt (fun t : ℝ => toE (t, b)) (toE (1,0)) a at h'
    exact h'
  have hd : DifferentiableAt ℝ φ (toE (a,b)) :=
    hφ.differentiable (by norm_num : (1:WithTop ℕ∞) ≠ 0) |>.differentiableAt
  exact hd.hasFDerivAt.comp_hasDerivAt a hinner

lemma hasDerivAt_comp_toE_snd (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (a b : ℝ) :
    HasDerivAt (fun t => φ (toE (a, t))) (fderiv ℝ φ (toE (a,b)) (toE (0,1))) b := by
  have hinner : HasDerivAt (fun t : ℝ => toE (a, t)) (toE (0,1)) b := by
    have h : HasDerivAt (fun t : ℝ => (a, t)) (0,1) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    have h' := toE.hasFDerivAt.comp_hasDerivAt b h
    change HasDerivAt (fun t : ℝ => toE (a, t)) (toE (0,1)) b at h'
    exact h'
  have hd : DifferentiableAt ℝ φ (toE (a,b)) :=
    hφ.differentiable (by norm_num : (1:WithTop ℕ∞) ≠ 0) |>.differentiableAt
  exact hd.hasFDerivAt.comp_hasDerivAt b hinner

/-- Pointwise identity: the sum of squares of the two coordinate partial derivatives
of `φ ∘ toE` equals the squared operator norm of `fderiv φ`. -/
lemma partial_sq_eq_norm_fderiv_sq (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    (deriv (fun t => φ (toE (t, p.2))) p.1)^2 +
      (deriv (fun t => φ (toE (p.1, t))) p.2)^2 =
      ‖fderiv ℝ φ (toE p)‖^2 := by
  rw [(hasDerivAt_comp_toE_fst φ hφ p.1 p.2).deriv,
    (hasDerivAt_comp_toE_snd φ hφ p.1 p.2).deriv]
  rw [show toE (1,0) = (EuclideanSpace.basisFun (Fin 2) ℝ) 0 by
    simpa using toE_one_zero]
  rw [show toE (0,1) = (EuclideanSpace.basisFun (Fin 2) ℝ) 1 by
    simpa using toE_zero_one]
  have h := OrthonormalBasis.norm_dual (EuclideanSpace.basisFun (Fin 2) ℝ)
    (fderiv ℝ φ (toE p))
  rw [Fin.sum_univ_two] at h
  rw [← h]

/-- The sharp 2D Poincare inequality on the open square
`(-1,1) × (-1,1) ⊆ EuclideanSpace ℝ (Fin 2)`. -/
lemma poincare_square (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 1 ∧ |x 1| < 1}) :
    (Real.pi^2/2) * (∫ x, (φ x)^2) ≤ ∫ x, ‖fderiv ℝ φ x‖^2 := by
  let ψ : ℝ × ℝ → ℝ := fun p => φ (toE p)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp toE.contDiff
  have hsuppψ : tsupport ψ ⊆ Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1 := by
    intro p hp
    have hp' : toE p ∈ {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 1 ∧ |x 1| < 1} := by
      by_contra h
      have hnot : toE p ∉ tsupport φ := fun hmem => h (hsupp hmem)
      have heq : φ =ᶠ[𝓝 (toE p)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hcomp : ψ =ᶠ[𝓝 p] 0 := (toE.continuous.tendsto p).eventually heq
      exact (notMem_tsupport_iff_eventuallyEq.mpr hcomp) hp
    have hp'' : p.1 ∈ Set.Ioo (-1:ℝ) 1 ∧ p.2 ∈ Set.Ioo (-1:ℝ) 1 := by
      rw [toE_apply] at hp'
      simpa [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt, WithLp.ofLp_toLp] using hp'
    exact ⟨hp''.1, hp''.2⟩
  have hmain := poincare_prod ψ hψ hsuppψ
  have hmp := measurePreserving_toE
  have hleft : ∫ p : ℝ × ℝ, (ψ p)^2 = ∫ x : EuclideanSpace ℝ (Fin 2), (φ x)^2 := by
    simpa [ψ, Function.comp_def] using hmp.integral_comp
      (toE.toHomeomorph.measurableEmbedding) (fun x : EuclideanSpace ℝ (Fin 2) => (φ x)^2)
  have hright : ∫ p : ℝ × ℝ,
      ((deriv (fun t => ψ (t, p.2)) p.1)^2 + (deriv (fun t => ψ (p.1, t)) p.2)^2) =
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ φ x‖^2 := by
    have hfun : (fun p : ℝ × ℝ =>
        ((deriv (fun t => ψ (t, p.2)) p.1)^2 + (deriv (fun t => ψ (p.1, t)) p.2)^2)) =
        fun p : ℝ × ℝ => ‖fderiv ℝ φ (toE p)‖^2 := by
      funext p
      exact partial_sq_eq_norm_fderiv_sq φ hφ p
    rw [hfun]
    simpa [Function.comp_def] using hmp.integral_comp
      (toE.toHomeomorph.measurableEmbedding) (fun x : EuclideanSpace ℝ (Fin 2) => ‖fderiv ℝ φ x‖^2)
  rw [hleft, hright] at hmain
  exact hmain

/-- The inner radius `1 - 1/n`. -/
def a (n : ℕ) : ℝ := 1 - 1 / (n : ℝ)

/-- The width of the transition region, `(1 - a n ^ 2) / 2`. -/
def c (n : ℕ) : ℝ := (1 - (a n) ^ 2) / 2

/-- A smooth cutoff equal to `0` outside `[-a n, a n]`, equal to `1` on
`[-sqrt ((1 + a n ^ 2)/2), sqrt ((1 + a n ^ 2)/2)]`, and converging to `1`
on `(-1,1)`. -/
def chi (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((a n) ^ 2 - x ^ 2) / c n)

lemma a_pos {n : ℕ} (hn : 2 ≤ n) : 0 < a n := by
  simp only [a]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 / (n : ℝ) ≤ 1 / 2 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
  linarith

lemma a_lt_one' {n : ℕ} (hn : 0 < n) : a n < 1 := by
  simp only [a]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < 1 / (n : ℝ) := by positivity
  linarith

lemma c_pos {n : ℕ} (hn : 2 ≤ n) : 0 < c n := by
  simp only [c]
  have ha0 := a_pos hn
  have ha1 : a n < 1 := a_lt_one' (by omega : 0 < n)
  nlinarith

lemma c_eq {n : ℕ} (hn : 2 ≤ n) : c n = (1 - a n) * (1 + a n) / 2 := by
  simp only [c]
  ring

lemma one_sub_a {n : ℕ} (hn : 0 < n) : 1 - a n = 1 / (n : ℝ) := by
  simp only [a]
  ring

lemma c_ge {n : ℕ} (hn : 2 ≤ n) : 1 / (2 * (n : ℝ)) ≤ c n := by
  rw [c_eq hn, one_sub_a (by omega : 0 < n)]
  have ha0 : 0 ≤ a n := (a_pos hn).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h : (1 / 2 : ℝ) ≤ (1 + a n) / 2 := by linarith
  calc 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) * (1 / 2) := by ring
    _ ≤ (1 / (n : ℝ)) * ((1 + a n) / 2) := by
      apply mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / (n : ℝ) * (1 + a n) / 2 := by ring

lemma chi_contDiff (n : ℕ) : ContDiff ℝ 1 (chi n) := by
  unfold chi
  apply Real.smoothTransition.contDiff.comp
  apply ContDiff.div_const
  apply ContDiff.sub contDiff_const
  exact contDiff_id.pow 2

lemma chi_nonneg (n : ℕ) (x : ℝ) : 0 ≤ chi n x :=
  Real.smoothTransition.nonneg _

lemma chi_le_one (n : ℕ) (x : ℝ) : chi n x ≤ 1 :=
  Real.smoothTransition.le_one _

lemma chi_eq_one_of_sq_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ^ 2 ≤ (a n) ^ 2 - c n) : chi n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (c_pos hn)]
  linarith


lemma chi_eq_zero_of_sq_ge {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : (a n) ^ 2 ≤ x ^ 2) : chi n x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · exact (c_pos hn).le

lemma chi_tsupport_subset {n : ℕ} (hn : 2 ≤ n) :
    tsupport (chi n) ⊆ Set.Ioo (-1 : ℝ) 1 := by
  have hsupp : Function.support (chi n) ⊆ Set.Icc (-a n) (a n) := by
    intro x hx
    have hx' : x ^ 2 < (a n) ^ 2 := by
      by_contra h
      push Not at h
      have hzero : chi n x = 0 := chi_eq_zero_of_sq_ge hn h
      exact hx (by simpa [Function.mem_support] using hzero)
    have ha := a_pos hn
    rw [Set.mem_Icc]
    constructor <;> nlinarith [sq_nonneg x, hx', ha]
  have hcl : tsupport (chi n) ⊆ Set.Icc (-a n) (a n) := by
    rw [tsupport]
    exact closure_minimal hsupp isClosed_Icc
  intro x hx
  have hx' := hcl hx
  have ha := a_lt_one' (by omega : 0 < n)
  rw [Set.mem_Ioo]
  constructor <;> linarith [hx'.1, hx'.2, ha]

lemma chi_hasCompactSupport {n : ℕ} (hn : 2 ≤ n) : HasCompactSupport (chi n) := by
  apply HasCompactSupport.intro (K := Set.Icc (-a n) (a n)) isCompact_Icc
  intro x hx
  by_contra hne
  have hx' : x ^ 2 < (a n) ^ 2 := by
    by_contra h
    push Not at h
    have hzero : chi n x = 0 := chi_eq_zero_of_sq_ge hn h
    exact hne (by simpa [Function.mem_support] using hzero)
  have ha := a_pos hn
  apply hx
  rw [Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg x, hx', ha]

lemma chi_tendsto_one {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ => chi n x) atTop (nhds 1) := by
  have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have ha_tendsto : Tendsto (fun n : ℕ => a n) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have h := hconst.sub h1
    simpa [a, Function.comp_def] using h
  have hlim : Tendsto (fun n : ℕ => (3 * (a n) ^ 2 - 1) / 2) atTop (nhds 1) := by
    have h2 : Tendsto (fun n : ℕ => (a n) ^ 2) atTop (nhds 1) := by
      simpa using ha_tendsto.pow 2
    have h3 : Tendsto (fun n : ℕ => 3 * (a n) ^ 2 - 1) atTop (nhds (3 * 1 - 1)) :=
      (h2.const_mul 3).sub tendsto_const_nhds
    have h4 := h3.div_const 2
    convert h4 using 1
    norm_num
  have hev : ∀ᶠ n : ℕ in atTop, x ^ 2 < (3 * (a n) ^ 2 - 1) / 2 :=
    hlim.eventually (Ioi_mem_nhds (by simpa using hx2))
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hev, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  apply chi_eq_one_of_sq_le hn2
  have hc : (a n) ^ 2 - c n = (3 * (a n) ^ 2 - 1) / 2 := by
    simp only [c]
    ring
  rw [hc]
  exact hn.le


lemma deriv_smoothTransition_eq_zero_of_neg {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 t] 0 := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [heq.deriv_eq]
  simp

lemma deriv_smoothTransition_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 t] 1 := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [heq.deriv_eq]
  simp

lemma deriv_smoothTransition_zero : deriv Real.smoothTransition 0 = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  have h1 : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0)
      (nhds (deriv Real.smoothTransition 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 0) (nhds 0) := tendsto_const_nhds
  have heq : deriv Real.smoothTransition =ᶠ[𝓝[<] 0] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact deriv_smoothTransition_eq_zero_of_neg ht
  haveI : (𝓝[<] (0 : ℝ)).NeBot := nhdsLT_neBot 0
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2 heq

lemma deriv_smoothTransition_one : deriv Real.smoothTransition 1 = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  have h1 : Tendsto (deriv Real.smoothTransition) (𝓝[>] 1)
      (nhds (deriv Real.smoothTransition 1)) :=
    (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 1) (nhds 0) := tendsto_const_nhds
  have heq : deriv Real.smoothTransition =ᶠ[𝓝[>] 1] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact deriv_smoothTransition_eq_zero_of_one_lt ht
  haveI : (𝓝[>] (1 : ℝ)).NeBot := nhdsGT_neBot 1
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2 heq

lemma deriv_smoothTransition_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_eq_of_le ht with h | h
  · exact deriv_smoothTransition_eq_zero_of_neg h
  · rw [h]
    exact deriv_smoothTransition_zero

lemma deriv_smoothTransition_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_eq_of_le ht with h | h
  · exact deriv_smoothTransition_eq_zero_of_one_lt h
  · rw [← h]
    exact deriv_smoothTransition_one

lemma hasCompactSupport_deriv_smoothTransition :
    HasCompactSupport (deriv Real.smoothTransition) := by
  apply HasCompactSupport.intro (K := Set.Icc (0 : ℝ) 1) isCompact_Icc
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx0 | hx1
  · exact deriv_smoothTransition_eq_zero_of_neg hx0
  · exact deriv_smoothTransition_eq_zero_of_one_lt hx1

lemma exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hasCompactSupport_deriv_smoothTransition
  refine ⟨M, ?_, ?_⟩
  · have := hM 0
    rw [deriv_smoothTransition_zero] at this
    simpa using this
  · intro t
    simpa [Real.norm_eq_abs] using hM t

lemma hasDerivAt_chi (n : ℕ) (x : ℝ) :
    HasDerivAt (chi n)
      (deriv Real.smoothTransition (((a n) ^ 2 - x ^ 2) / c n) * (-(2 * x) / c n)) x := by
  unfold chi
  have hg : HasDerivAt (fun y : ℝ => ((a n) ^ 2 - y ^ 2) / c n) (-(2 * x) / c n) x := by
    have h1 : HasDerivAt (fun y : ℝ => (a n) ^ 2 - y ^ 2) (-(2 * x)) x := by
      have h := (hasDerivAt_const x ((a n) ^ 2)).sub ((hasDerivAt_id x).pow 2)
      convert h using 1
      · rfl
      · rfl
      · funext y
        simp [Pi.sub_apply]
      · norm_num
    exact h1.div_const _
  have hd : DifferentiableAt ℝ Real.smoothTransition (((a n) ^ 2 - x ^ 2) / c n) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) |>.differentiableAt
  exact hd.hasDerivAt.comp x hg

lemma deriv_chi (n : ℕ) (x : ℝ) :
    deriv (chi n) x =
      deriv Real.smoothTransition (((a n) ^ 2 - x ^ 2) / c n) * (-(2 * x) / c n) :=
  (hasDerivAt_chi n x).deriv

lemma deriv_chi_tendsto_zero {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ => deriv (chi n) x) atTop (nhds 0) := by
  have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have ha_tendsto : Tendsto (fun n : ℕ => a n) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have h := hconst.sub h1
    simpa [a, Function.comp_def] using h
  have hlim : Tendsto (fun n : ℕ => (3 * (a n) ^ 2 - 1) / 2) atTop (nhds 1) := by
    have h2 : Tendsto (fun n : ℕ => (a n) ^ 2) atTop (nhds 1) := by
      simpa using ha_tendsto.pow 2
    have h3 : Tendsto (fun n : ℕ => 3 * (a n) ^ 2 - 1) atTop (nhds (3 * 1 - 1)) :=
      (h2.const_mul 3).sub tendsto_const_nhds
    have h4 := h3.div_const 2
    convert h4 using 1
    norm_num
  have hev : ∀ᶠ n : ℕ in atTop, x ^ 2 < (3 * (a n) ^ 2 - 1) / 2 :=
    hlim.eventually (Ioi_mem_nhds (by simpa using hx2))
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hev, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  rw [deriv_chi]
  have hg : 1 < ((a n) ^ 2 - x ^ 2) / c n := by
    rw [lt_div_iff₀ (c_pos hn2)]
    have hc : (a n) ^ 2 - c n = (3 * (a n) ^ 2 - 1) / 2 := by
      simp only [c]
      ring
    linarith
  rw [deriv_smoothTransition_eq_zero_of_one_lt hg]
  simp


lemma abs_cos_pi_mul_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos (Real.pi * x / 2)| ≤ Real.pi / 2 * (1 - |x|) := by
  have hx' : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx
  by_cases hx0 : 0 ≤ x
  · have h := Real.abs_cos_sub_cos_le (Real.pi * x / 2) (Real.pi / 2)
    rw [Real.cos_pi_div_two, sub_zero] at h
    have h2 : |Real.pi * x / 2 - Real.pi / 2| = Real.pi / 2 * (1 - x) := by
      rw [show Real.pi * x / 2 - Real.pi / 2 = Real.pi / 2 * (x - 1) by ring]
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.pi / 2)]
      rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
      ring
    rw [h2] at h
    rw [abs_of_nonneg hx0]
    exact h
  · push Not at hx0
    have h := Real.abs_cos_sub_cos_le (Real.pi * x / 2) (-(Real.pi / 2))
    rw [Real.cos_neg, Real.cos_pi_div_two, sub_zero] at h
    have h2 : |Real.pi * x / 2 - (-(Real.pi / 2))| = Real.pi / 2 * (1 + x) := by
      rw [show Real.pi * x / 2 - (-(Real.pi / 2)) = Real.pi / 2 * (x + 1) by ring]
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.pi / 2)]
      rw [abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      ring
    rw [h2] at h
    rw [abs_of_neg hx0]
    rw [show 1 - -x = 1 + x by ring]
    exact h

lemma one_sub_abs_le_of_deriv_chi_ne {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hne : deriv (chi n) x ≠ 0) :
    1 - |x| ≤ 2 / (n : ℝ) := by
  rw [deriv_chi] at hne
  have hg_ne : deriv Real.smoothTransition (((a n) ^ 2 - x ^ 2) / c n) ≠ 0 := by
    intro hzero
    exact hne (by rw [hzero]; simp)
  have hg_pos : 0 < ((a n) ^ 2 - x ^ 2) / c n := by
    by_contra h
    push Not at h
    exact hg_ne (deriv_smoothTransition_eq_zero_of_nonpos h)
  have hg_lt_one : ((a n) ^ 2 - x ^ 2) / c n < 1 := by
    by_contra h
    push Not at h
    exact hg_ne (deriv_smoothTransition_eq_zero_of_one_le h)
  have hcpos := c_pos hn
  have hx_sq_gt : (a n) ^ 2 - c n < x ^ 2 := by
    have h := (div_lt_one hcpos).mp hg_lt_one
    linarith
  have ha := a_pos hn
  have hx_abs_lt_one : |x| < 1 := abs_lt.mpr ⟨hx.1, hx.2⟩
  have hx_abs_nonneg : 0 ≤ |x| := abs_nonneg x
  have hx_abs_pos : 0 < |x| := by
    by_contra h
    push Not at h
    have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg x))
    rw [hx0] at hne
    simp [deriv_chi] at hne
  have hx_abs_gt : Real.sqrt ((a n) ^ 2 - c n) < |x| := by
    rcases le_or_gt 0 ((a n) ^ 2 - c n) with hnonneg | hneg
    · rw [← Real.sqrt_sq hx_abs_nonneg]
      apply Real.sqrt_lt_sqrt hnonneg
      simpa [sq_abs] using hx_sq_gt
    · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]
      exact hx_abs_pos
  rcases le_or_gt 0 ((a n) ^ 2 - c n) with hnonneg | hneg
  · have hn3 : 3 ≤ n := by
      by_contra h
      have hn2 : n = 2 := by omega
      subst hn2
      norm_num [a, c] at hnonneg
    have hsqrt_ge : 1 - 2 / (n : ℝ) ≤ Real.sqrt ((a n) ^ 2 - c n) := by
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hn0 : (0 : ℝ) < n := by positivity
      have hnonneg' : 0 ≤ 1 - 2 / (n : ℝ) := by
        have h2 : 2 / (n : ℝ) ≤ 2 / 3 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
        linarith
      have hsq : Real.sqrt ((1 - 2 / (n : ℝ)) ^ 2) = 1 - 2 / (n : ℝ) :=
        Real.sqrt_sq hnonneg'
      rw [← hsq]
      apply Real.sqrt_le_sqrt
      simp only [a, c]
      field_simp
      nlinarith
    linarith
  · have hn2 : n = 2 := by
      by_contra h
      have hn3 : 3 ≤ n := by omega
      have hnonneg : 0 ≤ (a n) ^ 2 - c n := by
        have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        simp only [a, c]
        field_simp
        nlinarith
      linarith
    subst hn2
    norm_num

lemma abs_deriv_chi_le {n : ℕ} (hn : 2 ≤ n) {M : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {x : ℝ} (hx : |x| ≤ 1) :
    |deriv (chi n) x| ≤ 4 * M * (n : ℝ) := by
  rw [deriv_chi]
  rw [abs_mul]
  have h2 : |-(2 * x) / c n| = 2 * |x| / c n := by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (c_pos hn)]
    ring
  rw [h2]
  have h1 : |deriv Real.smoothTransition (((a n) ^ 2 - x ^ 2) / c n)| ≤ M := hM _
  have hcpos := c_pos hn
  have hc := c_ge hn
  have hM0 : 0 ≤ M := by
    have := hM 0
    rw [deriv_smoothTransition_zero] at this
    simpa using this
  calc |deriv Real.smoothTransition (((a n) ^ 2 - x ^ 2) / c n)| * (2 * |x| / c n)
      ≤ M * (2 * |x| / c n) := by
        apply mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ M * (4 * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hM0
        rw [div_le_iff₀ hcpos]
        have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hc' : 2 ≤ 4 * (n : ℝ) * c n := by
          have h := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
          have heq : 4 * (n : ℝ) * (1 / (2 * (n : ℝ))) = 2 := by
            field_simp [hn'.ne']
            ring
          linarith
        nlinarith
    _ = 4 * M * (n : ℝ) := by ring

lemma abs_cos_mul_deriv_chi_le {n : ℕ} (hn : 2 ≤ n) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |Real.cos (Real.pi * x / 2) * deriv (chi n) x| ≤ 4 * Real.pi * M := by
  by_cases hzero : deriv (chi n) x = 0
  · rw [hzero, mul_zero, abs_zero]
    positivity
  · have h1 : 1 - |x| ≤ 2 / (n : ℝ) := one_sub_abs_le_of_deriv_chi_ne hn hx hzero
    have hxabs : |x| ≤ 1 := le_of_lt (abs_lt.mpr ⟨hx.1, hx.2⟩)
    have h2 : |Real.cos (Real.pi * x / 2)| ≤ Real.pi / 2 * (1 - |x|) :=
      abs_cos_pi_mul_le hxabs
    have h3 : |deriv (chi n) x| ≤ 4 * M * (n : ℝ) :=
      abs_deriv_chi_le (by omega : 2 ≤ n) hM hxabs
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc |Real.cos (Real.pi * x / 2) * deriv (chi n) x|
        = |Real.cos (Real.pi * x / 2)| * |deriv (chi n) x| := abs_mul _ _
      _ ≤ (Real.pi / 2 * (1 - |x|)) * (4 * M * (n : ℝ)) := by
          apply mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
      _ ≤ (Real.pi / 2 * (2 / (n : ℝ))) * (4 * M * (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * Real.pi * M := by
          field_simp [hn'.ne']


lemma chi_zero : chi 0 = 0 := by
  funext x
  simp [chi, c, a]

lemma chi_one : chi 1 = 0 := by
  funext x
  unfold chi
  apply Real.smoothTransition.zero_of_nonpos
  simp only [c, a]
  norm_num
  nlinarith [sq_nonneg x]

def f (n : ℕ) (x : ℝ) : ℝ := Real.cos (Real.pi * x / 2) * chi n x

lemma f_contDiff (n : ℕ) : ContDiff ℝ 1 (f n) := by
  unfold f
  apply ContDiff.mul
  · exact Real.contDiff_cos.comp (by fun_prop)
  · exact chi_contDiff n

lemma f_hasCompactSupport (n : ℕ) : HasCompactSupport (f n) := by
  unfold f
  by_cases hn : 2 ≤ n
  · exact (chi_hasCompactSupport hn).mul_left
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · rw [chi_zero]
      apply HasCompactSupport.intro (K := (∅ : Set ℝ)) isCompact_empty
      intro x hx
      simp
    · rw [chi_one]
      apply HasCompactSupport.intro (K := (∅ : Set ℝ)) isCompact_empty
      intro x hx
      simp

lemma tsupport_mul_subset_right (g h : ℝ → ℝ) : tsupport (g * h) ⊆ tsupport h := by
  rw [tsupport, tsupport]
  exact closure_mono (Function.support_mul_subset_right g h)

lemma f_tsupport_subset (n : ℕ) : tsupport (f n) ⊆ Set.Ioo (-1 : ℝ) 1 := by
  unfold f
  by_cases hn : 2 ≤ n
  · exact (tsupport_mul_subset_right _ _).trans (chi_tsupport_subset hn)
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · rw [chi_zero]; simp
    · rw [chi_one]; simp

lemma f_ne_zero {n : ℕ} (hn : 2 ≤ n) : f n ≠ 0 := by
  intro h
  have h0 : chi n 0 = 0 := by
    have := congrFun h 0
    simpa [f] using this
  have hchi_pos : 0 < chi n 0 := by
    unfold chi
    apply Real.smoothTransition.pos_of_pos
    apply div_pos
    · nlinarith [pow_pos (a_pos hn) 2]
    · exact c_pos hn
  linarith

lemma integral_cos_sq_pi_div_two :
    ∫ x in Set.Ioo (-1 : ℝ) 1, (Real.cos (Real.pi * x / 2)) ^ 2 = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ => (Real.cos x) ^ 2) (a := (-1 : ℝ)) (b := 1) (c := Real.pi / 2)
    (by positivity : Real.pi / 2 ≠ 0)
  simp_rw [show ∀ x : ℝ, Real.pi * x / 2 = Real.pi / 2 * x by intro x; ring]
  rw [h]
  have hpi : Real.pi / 2 * (-1) = -(Real.pi / 2) := by ring
  have hpi' : Real.pi / 2 * 1 = Real.pi / 2 := by ring
  rw [hpi, hpi']
  rw [integral_cos_sq]
  rw [Real.cos_pi_div_two, Real.cos_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

lemma integral_sin_sq_pi_div_two :
    ∫ x in Set.Ioo (-1 : ℝ) 1, (Real.sin (Real.pi * x / 2)) ^ 2 = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ => (Real.sin x) ^ 2) (a := (-1 : ℝ)) (b := 1) (c := Real.pi / 2)
    (by positivity : Real.pi / 2 ≠ 0)
  simp_rw [show ∀ x : ℝ, Real.pi * x / 2 = Real.pi / 2 * x by intro x; ring]
  rw [h]
  have hpi : Real.pi / 2 * (-1) = -(Real.pi / 2) := by ring
  have hpi' : Real.pi / 2 * 1 = Real.pi / 2 := by ring
  rw [hpi, hpi']
  rw [integral_sin_sq]
  rw [Real.cos_pi_div_two, Real.cos_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

lemma tendsto_integral_f_sq :
    Tendsto (fun n : ℕ => ∫ x : ℝ, (f n x) ^ 2) atTop (nhds 1) := by
  let F : ℕ → ℝ → ℝ := fun n x => (f n x) ^ 2
  have hbound_int : Integrable (Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ => (1 : ℝ))) volume := by
    have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-1 : ℝ) 1) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; norm_num)
    exact h.integrable_indicator measurableSet_Ioo
  have hbound : ∀ n : ℕ, ∀ᵐ x : ℝ ∂volume,
      ‖F n x‖ ≤ Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ => (1 : ℝ)) x := by
    intro n
    filter_upwards with x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hf_abs : |f n x| ≤ 1 := by
        rw [f, abs_mul, abs_of_nonneg (chi_nonneg n x)]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (chi_nonneg n x) (chi_le_one n x)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (f n x), sq_abs (f n x)]
    · rw [Set.indicator_of_notMem hx]
      have hzero : f n x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hmem => hx (f_tsupport_subset n hmem))
      simp [F, hzero]
  have hlim : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ => F n x) atTop
        (nhds (Set.indicator (Set.Ioo (-1 : ℝ) 1)
          (fun x => (Real.cos (Real.pi * x / 2)) ^ 2) x)) := by
    filter_upwards with x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · have hchi := chi_tendsto_one hx
      have hconst : Tendsto (fun _ : ℕ => Real.cos (Real.pi * x / 2)) atTop
          (nhds (Real.cos (Real.pi * x / 2))) := tendsto_const_nhds
      have h := (hconst.mul hchi).pow 2
      simpa [F, f, Set.indicator_of_mem hx] using h
    · have hzero : ∀ n : ℕ, f n x = 0 := fun n =>
        image_eq_zero_of_notMem_tsupport (fun hmem => hx (f_tsupport_subset n hmem))
      apply tendsto_nhds_of_eventually_eq
      filter_upwards with n
      simp [F, hzero n, Set.indicator_of_notMem hx]
  have hmain : Tendsto (fun n : ℕ => ∫ x : ℝ, F n x) atTop
      (nhds (∫ x : ℝ, Set.indicator (Set.Ioo (-1 : ℝ) 1)
        (fun x => (Real.cos (Real.pi * x / 2)) ^ 2) x)) :=
    tendsto_integral_of_dominated_convergence
      (Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ => (1 : ℝ)))
      (fun n => (f_contDiff n).continuous.aestronglyMeasurable.pow 2)
      hbound_int hbound hlim
  have hg : ∫ x : ℝ, Set.indicator (Set.Ioo (-1 : ℝ) 1)
      (fun x => (Real.cos (Real.pi * x / 2)) ^ 2) x = 1 := by
    rw [integral_indicator measurableSet_Ioo]
    exact integral_cos_sq_pi_div_two
  simpa [F, hg] using hmain


lemma hasDerivAt_cosFun (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x / 2))
      (-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 : HasDerivAt (fun x : ℝ => Real.pi * x / 2) (Real.pi / 2) x :=
    h1.div_const 2
  have hcos : HasDerivAt Real.cos (-Real.sin (Real.pi * x / 2)) (Real.pi * x / 2) :=
    Real.hasDerivAt_cos _
  have h := hcos.comp x h2
  convert h using 1
  · rfl
  · rfl
  · rfl
  · ring

lemma deriv_f (n : ℕ) (x : ℝ) :
    deriv (f n) x =
      (-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) * chi n x +
      Real.cos (Real.pi * x / 2) * deriv (chi n) x := by
  unfold f
  have hcos := hasDerivAt_cosFun x
  have hchi : HasDerivAt (chi n) (deriv (chi n) x) x :=
    (chi_contDiff n).differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt.hasDerivAt
  exact (hcos.mul hchi).deriv

lemma tendsto_integral_deriv_f_sq :
    Tendsto (fun n : ℕ => ∫ x : ℝ, (deriv (f n) x) ^ 2) atTop (nhds (Real.pi ^ 2 / 4)) := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_smoothTransition_bound
  let C : ℝ := Real.pi / 2 + 4 * Real.pi * M
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  let F : ℕ → ℝ → ℝ := fun n x => (deriv (f n) x) ^ 2
  have hbound_int : Integrable (Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ => C ^ 2)) volume := by
    have h : IntegrableOn (fun _ : ℝ => C ^ 2) (Set.Ioo (-1 : ℝ) 1) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; norm_num)
    exact h.integrable_indicator measurableSet_Ioo
  have hderiv_bound : ∀ n : ℕ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1, |deriv (f n) x| ≤ C := by
    intro n x hx
    by_cases hn : 2 ≤ n
    · rw [deriv_f]
      calc |(-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) * chi n x +
            Real.cos (Real.pi * x / 2) * deriv (chi n) x|
          ≤ |(-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) * chi n x| +
            |Real.cos (Real.pi * x / 2) * deriv (chi n) x| := abs_add_le _ _
        _ ≤ Real.pi / 2 + 4 * Real.pi * M := by
            apply add_le_add
            · rw [abs_mul]
              have h1 : |-(Real.pi / 2) * Real.sin (Real.pi * x / 2)| ≤ Real.pi / 2 := by
                rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
                nlinarith [Real.abs_sin_le_one (Real.pi * x / 2),
                  abs_nonneg (Real.sin (Real.pi * x / 2)), Real.pi_pos]
              have h2 : |chi n x| ≤ 1 := by
                rw [abs_of_nonneg (chi_nonneg n x)]
                exact chi_le_one n x
              have hmul : |-(Real.pi / 2) * Real.sin (Real.pi * x / 2)| * |chi n x| ≤
                  (Real.pi / 2) * 1 :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              simpa using hmul
            · exact abs_cos_mul_deriv_chi_le hn hM0 hM hx
        _ = C := rfl
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · have hf0 : f 0 = 0 := by
          funext y
          simp [f, chi_zero]
        rw [hf0]
        simpa using hC0
      · have hf1 : f 1 = 0 := by
          funext y
          simp [f, chi_one]
        rw [hf1]
        simpa using hC0
  have hbound : ∀ n : ℕ, ∀ᵐ x : ℝ ∂volume,
      ‖F n x‖ ≤ Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ => C ^ 2) x := by
    intro n
    filter_upwards with x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := hderiv_bound n x hx
      nlinarith [abs_nonneg (deriv (f n) x), sq_abs (deriv (f n) x), sq_nonneg C]
    · rw [Set.indicator_of_notMem hx]
      have hzero : f n =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hmem => hx (f_tsupport_subset n hmem))
      have hderiv : deriv (f n) x = 0 := by
        rw [hzero.deriv_eq]
        simp
      simp [F, hderiv]
  have hlim : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ => F n x) atTop
        (nhds (Set.indicator (Set.Ioo (-1 : ℝ) 1)
          (fun x => (-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) ^ 2) x)) := by
    filter_upwards with x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · have hchi := chi_tendsto_one hx
      have hdchi := deriv_chi_tendsto_zero hx
      have hconst1 : Tendsto (fun _ : ℕ => -(Real.pi / 2) * Real.sin (Real.pi * x / 2)) atTop
          (nhds (-(Real.pi / 2) * Real.sin (Real.pi * x / 2))) := tendsto_const_nhds
      have hconst2 : Tendsto (fun _ : ℕ => Real.cos (Real.pi * x / 2)) atTop
          (nhds (Real.cos (Real.pi * x / 2))) := tendsto_const_nhds
      have hsum : Tendsto (fun n : ℕ =>
          (-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) * chi n x +
          Real.cos (Real.pi * x / 2) * deriv (chi n) x) atTop
          (nhds ((-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) * 1 +
            Real.cos (Real.pi * x / 2) * 0)) :=
        (hconst1.mul hchi).add (hconst2.mul hdchi)
      have hsq := hsum.pow 2
      simpa [F, deriv_f, Set.indicator_of_mem hx] using hsq
    · have hzero : ∀ n : ℕ, deriv (f n) x = 0 := by
        intro n
        have hz : f n =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (fun hmem => hx (f_tsupport_subset n hmem))
        rw [hz.deriv_eq]
        simp
      apply tendsto_nhds_of_eventually_eq
      filter_upwards with n
      simp [F, hzero n, Set.indicator_of_notMem hx]
  have hmain : Tendsto (fun n : ℕ => ∫ x : ℝ, F n x) atTop
      (nhds (∫ x : ℝ, Set.indicator (Set.Ioo (-1 : ℝ) 1)
        (fun x => (-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) ^ 2) x)) :=
    tendsto_integral_of_dominated_convergence
      (Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ => C ^ 2))
      (fun n => ((f_contDiff n).continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)).aestronglyMeasurable.pow 2)
      hbound_int hbound hlim
  have hg : ∫ x : ℝ, Set.indicator (Set.Ioo (-1 : ℝ) 1)
      (fun x => (Real.pi / 2 * Real.sin (Real.pi * x / 2)) ^ 2) x = Real.pi ^ 2 / 4 := by
    rw [integral_indicator measurableSet_Ioo]
    have hfun : (fun x : ℝ => (Real.pi / 2 * Real.sin (Real.pi * x / 2)) ^ 2) =
        fun x : ℝ => (Real.pi ^ 2 / 4) * (Real.sin (Real.pi * x / 2)) ^ 2 := by
      funext x
      ring
    rw [hfun, integral_const_mul, integral_sin_sq_pi_div_two]
    ring
  simpa [F, hg] using hmain

/-- The product test function on `ℝ × ℝ`: `ψ_n(x,y) = f_n(x) f_n(y)`. -/
def psi (n : ℕ) : ℝ × ℝ → ℝ := fun p => f n p.1 * f n p.2

/-- The product test function on `EuclideanSpace ℝ (Fin 2)`, obtained by transporting `ψ_n`. -/
def phi (n : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => psi n (toE.symm x)

lemma toE_fst (p : ℝ × ℝ) : (toE p) 0 = p.1 := by
  rcases p with ⟨a, b⟩
  rw [toE_apply]
  simp

lemma toE_snd (p : ℝ × ℝ) : (toE p) 1 = p.2 := by
  rcases p with ⟨a, b⟩
  rw [toE_apply]
  simp

lemma psi_contDiff (n : ℕ) : ContDiff ℝ 1 (psi n) := by
  unfold psi
  exact ((f_contDiff n).comp contDiff_fst).mul ((f_contDiff n).comp contDiff_snd)

lemma phi_contDiff (n : ℕ) : ContDiff ℝ 1 (phi n) :=
  (psi_contDiff n).comp toE.symm.contDiff

lemma tsupport_comp_homeomorph {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Zero γ] (e : α ≃ₜ β) (g : β → γ) :
    tsupport (g ∘ e) = e ⁻¹' tsupport g := by
  rw [tsupport, tsupport, Function.support_comp_eq_preimage]
  exact (e.preimage_closure (Function.support g)).symm

lemma psi_tsupport_subset {n : ℕ} (hn : 2 ≤ n) :
    tsupport (psi n) ⊆ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  intro p hp
  have hfst : p.1 ∈ tsupport (f n) := by
    by_contra h
    have hev : f n =ᶠ[𝓝 p.1] 0 := notMem_tsupport_iff_eventuallyEq.mp h
    have hev2 : psi n =ᶠ[𝓝 p] 0 := by
      filter_upwards [hev.comp_tendsto (continuous_fst.tendsto p)] with q hq
      have hq' : f n q.1 = 0 := by simpa [Function.comp_def] using hq
      simp [psi, hq']
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev2) hp
  have hsnd : p.2 ∈ tsupport (f n) := by
    by_contra h
    have hev : f n =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.mp h
    have hev2 : psi n =ᶠ[𝓝 p] 0 := by
      filter_upwards [hev.comp_tendsto (continuous_snd.tendsto p)] with q hq
      have hq' : f n q.2 = 0 := by simpa [Function.comp_def] using hq
      simp [psi, hq']
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev2) hp
  exact ⟨f_tsupport_subset n hfst, f_tsupport_subset n hsnd⟩

lemma phi_eq_comp (n : ℕ) :
    phi n = psi n ∘ ⇑(toE.symm.toHomeomorph) := by
  funext x
  simp [phi, ContinuousLinearEquiv.coe_toHomeomorph]

lemma phi_tsupport_subset {n : ℕ} (hn : 2 ≤ n) :
    tsupport (phi n) ⊆ {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 1 ∧ |x 1| < 1} := by
  intro x hx
  have hx' : toE.symm x ∈ tsupport (psi n) := by
    rw [phi_eq_comp] at hx
    rw [tsupport_comp_homeomorph] at hx
    exact hx
  have hp := psi_tsupport_subset hn hx'
  constructor
  · have h0 : x 0 = (toE.symm x).1 := by
      have h := toE_fst (toE.symm x)
      rwa [toE.apply_symm_apply] at h
    rw [h0]
    exact abs_lt.mpr hp.1
  · have h1 : x 1 = (toE.symm x).2 := by
      have h := toE_snd (toE.symm x)
      rwa [toE.apply_symm_apply] at h
    rw [h1]
    exact abs_lt.mpr hp.2

lemma isCompact_closedBox :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  have hEq : {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
      = toE '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      refine ⟨toE.symm x, ?_, toE.apply_symm_apply x⟩
      have h1 : (toE.symm x).1 = x 0 := by
        have h := toE_fst (toE.symm x)
        rwa [toE.apply_symm_apply] at h
      have h2 : (toE.symm x).2 = x 1 := by
        have h := toE_snd (toE.symm x)
        rwa [toE.apply_symm_apply] at h
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
      simp only [Set.mem_ofPred_eq] at hx
      have hx0 := abs_le.mp hx.1
      have hx1 := abs_le.mp hx.2
      constructor
      · rw [h1]; exact ⟨hx0.1, hx0.2⟩
      · rw [h2]; exact ⟨hx1.1, hx1.2⟩
    · rintro ⟨p, hp, rfl⟩
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      simp only [Set.mem_ofPred_eq]
      constructor
      · rw [toE_fst]; exact abs_le.mpr hp.1
      · rw [toE_snd]; exact abs_le.mpr hp.2
  rw [hEq]
  exact (isCompact_Icc.prod isCompact_Icc).image toE.continuous

lemma phi_hasCompactSupport {n : ℕ} (hn : 2 ≤ n) : HasCompactSupport (phi n) := by
  change IsCompact (tsupport (phi n))
  exact IsCompact.of_isClosed_subset isCompact_closedBox (isClosed_tsupport _)
    (fun x hx => by
      have h := phi_tsupport_subset hn hx
      exact ⟨le_of_lt h.1, le_of_lt h.2⟩)

lemma f_zero_pos {n : ℕ} (hn : 2 ≤ n) : 0 < f n 0 := by
  have hchi : 0 < chi n 0 := by
    unfold chi
    apply Real.smoothTransition.pos_of_pos
    apply div_pos
    · nlinarith [pow_pos (a_pos hn) 2]
    · exact c_pos hn
  simpa [f] using hchi

lemma phi_ne_zero {n : ℕ} (hn : 2 ≤ n) : phi n ≠ 0 := by
  intro h
  have h0 : phi n 0 = 0 := by rw [h]; rfl
  have hz : toE.symm (0 : EuclideanSpace ℝ (Fin 2)) = 0 := map_zero toE.symm
  have hsq : (f n 0) ^ 2 = 0 := by
    simpa [phi, psi, hz, pow_two] using h0
  have hpos := f_zero_pos hn
  nlinarith [sq_pos_of_pos hpos]


/-! ## The one-dimensional integrals `A n` and `B n` -/

/-- The squared `L²` norm of the one-dimensional test function. -/
def A (n : ℕ) : ℝ := ∫ x : ℝ, (f n x) ^ 2

/-- The squared `L²` norm of the derivative of the one-dimensional test function. -/
def B (n : ℕ) : ℝ := ∫ x : ℝ, (deriv (f n) x) ^ 2

lemma tendsto_A : Tendsto A atTop (nhds 1) := by
  change Tendsto (fun n : ℕ => ∫ x : ℝ, (f n x) ^ 2) atTop (nhds 1)
  exact tendsto_integral_f_sq

lemma tendsto_B : Tendsto B atTop (nhds (Real.pi ^ 2 / 4)) := by
  change Tendsto (fun n : ℕ => ∫ x : ℝ, (deriv (f n) x) ^ 2) atTop (nhds (Real.pi ^ 2 / 4))
  exact tendsto_integral_deriv_f_sq

lemma integrable_f_sq (n : ℕ) : Integrable (fun x : ℝ => (f n x) ^ 2) volume := by
  have hcont : Continuous (fun x : ℝ => (f n x) ^ 2) := (f_contDiff n).continuous.pow 2
  have hsupp : HasCompactSupport (fun x : ℝ => (f n x) ^ 2) := by
    have h := (f_hasCompactSupport n).comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    simpa [Function.comp_def] using h
  exact hcont.integrable_of_hasCompactSupport hsupp

lemma integrable_deriv_f_sq (n : ℕ) :
    Integrable (fun x : ℝ => (deriv (f n) x) ^ 2) volume := by
  have hcont : Continuous (fun x : ℝ => (deriv (f n) x) ^ 2) := by
    have h : Continuous (deriv (f n)) :=
      (f_contDiff n).continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
    exact h.pow 2
  have hsupp : HasCompactSupport (fun x : ℝ => (deriv (f n) x) ^ 2) := by
    have h := (f_hasCompactSupport n).deriv.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    simpa [Function.comp_def] using h
  exact hcont.integrable_of_hasCompactSupport hsupp

/-! ## Product integrals on `ℝ × ℝ` -/

lemma integrable_psi_sq (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => (psi n p) ^ 2) (volume.prod volume) := by
  have hfun : (fun p : ℝ × ℝ => (psi n p) ^ 2)
      = fun p : ℝ × ℝ => (f n p.1) ^ 2 * (f n p.2) ^ 2 := by
    funext p
    rw [psi, mul_pow]
  rw [hfun]
  exact (integrable_f_sq n).mul_prod (integrable_f_sq n)

lemma integral_psi_sq (n : ℕ) :
    ∫ p : ℝ × ℝ, (psi n p) ^ 2 = A n * A n := by
  have hfun : (fun p : ℝ × ℝ => (psi n p) ^ 2)
      = Function.uncurry (fun a b : ℝ => (f n a) ^ 2 * (f n b) ^ 2) := by
    funext p
    rw [psi, mul_pow]
    rfl
  rw [hfun]
  have hprod : ∫ p : ℝ × ℝ, Function.uncurry (fun a b : ℝ => (f n a) ^ 2 * (f n b) ^ 2) p
      = ∫ a : ℝ, ∫ b : ℝ, (f n a) ^ 2 * (f n b) ^ 2 :=
    integral_prod _ (by rw [← hfun]; exact integrable_psi_sq n)
  rw [hprod]
  have hinner : ∀ a : ℝ, ∫ b : ℝ, (f n a) ^ 2 * (f n b) ^ 2 = (f n a) ^ 2 * A n := by
    intro a
    rw [integral_const_mul]
    rfl
  simp_rw [hinner]
  rw [integral_mul_const]
  rfl

lemma deriv_psi_fst (n : ℕ) (a b : ℝ) :
    deriv (fun t => psi n (t, b)) a = deriv (f n) a * f n b := by
  have h : HasDerivAt (fun t : ℝ => f n t * f n b) (deriv (f n) a * f n b) a :=
    (((f_contDiff n).differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt.hasDerivAt).mul_const (f n b)
  simpa [psi] using h.deriv

lemma deriv_psi_snd (n : ℕ) (a b : ℝ) :
    deriv (fun t => psi n (a, t)) b = f n a * deriv (f n) b := by
  have h : HasDerivAt (fun t : ℝ => f n a * f n t) (f n a * deriv (f n) b) b :=
    (((f_contDiff n).differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt.hasDerivAt).const_mul (f n a)
  simpa [psi] using h.deriv

lemma integrable_deriv_psi_fst_sq (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => (deriv (fun t => psi n (t, p.2)) p.1) ^ 2)
      (volume.prod volume) := by
  have hfun : (fun p : ℝ × ℝ => (deriv (fun t => psi n (t, p.2)) p.1) ^ 2)
      = fun p : ℝ × ℝ => (deriv (f n) p.1) ^ 2 * (f n p.2) ^ 2 := by
    funext p
    rw [deriv_psi_fst, mul_pow]
  rw [hfun]
  exact (integrable_deriv_f_sq n).mul_prod (integrable_f_sq n)

lemma integrable_deriv_psi_snd_sq (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => (deriv (fun t => psi n (p.1, t)) p.2) ^ 2)
      (volume.prod volume) := by
  have hfun : (fun p : ℝ × ℝ => (deriv (fun t => psi n (p.1, t)) p.2) ^ 2)
      = fun p : ℝ × ℝ => (f n p.1) ^ 2 * (deriv (f n) p.2) ^ 2 := by
    funext p
    rw [deriv_psi_snd, mul_pow]
  rw [hfun]
  exact (integrable_f_sq n).mul_prod (integrable_deriv_f_sq n)

lemma integral_deriv_psi_fst_sq (n : ℕ) :
    ∫ p : ℝ × ℝ, (deriv (fun t => psi n (t, p.2)) p.1) ^ 2 = B n * A n := by
  have hfun : (fun p : ℝ × ℝ => (deriv (fun t => psi n (t, p.2)) p.1) ^ 2)
      = Function.uncurry (fun a b : ℝ => (deriv (f n) a) ^ 2 * (f n b) ^ 2) := by
    funext p
    rw [deriv_psi_fst, mul_pow]
    rfl
  rw [hfun]
  have hprod : ∫ p : ℝ × ℝ,
      Function.uncurry (fun a b : ℝ => (deriv (f n) a) ^ 2 * (f n b) ^ 2) p
      = ∫ a : ℝ, ∫ b : ℝ, (deriv (f n) a) ^ 2 * (f n b) ^ 2 :=
    integral_prod _ (by rw [← hfun]; exact integrable_deriv_psi_fst_sq n)
  rw [hprod]
  have hinner : ∀ a : ℝ, ∫ b : ℝ, (deriv (f n) a) ^ 2 * (f n b) ^ 2 = (deriv (f n) a) ^ 2 * A n := by
    intro a
    rw [integral_const_mul]
    rfl
  simp_rw [hinner]
  rw [integral_mul_const]
  rfl

lemma integral_deriv_psi_snd_sq (n : ℕ) :
    ∫ p : ℝ × ℝ, (deriv (fun t => psi n (p.1, t)) p.2) ^ 2 = A n * B n := by
  have hfun : (fun p : ℝ × ℝ => (deriv (fun t => psi n (p.1, t)) p.2) ^ 2)
      = Function.uncurry (fun a b : ℝ => (f n a) ^ 2 * (deriv (f n) b) ^ 2) := by
    funext p
    rw [deriv_psi_snd, mul_pow]
    rfl
  rw [hfun]
  have hprod : ∫ p : ℝ × ℝ,
      Function.uncurry (fun a b : ℝ => (f n a) ^ 2 * (deriv (f n) b) ^ 2) p
      = ∫ a : ℝ, ∫ b : ℝ, (f n a) ^ 2 * (deriv (f n) b) ^ 2 :=
    integral_prod _ (by rw [← hfun]; exact integrable_deriv_psi_snd_sq n)
  rw [hprod]
  have hinner : ∀ a : ℝ, ∫ b : ℝ, (f n a) ^ 2 * (deriv (f n) b) ^ 2 = (f n a) ^ 2 * B n := by
    intro a
    rw [integral_const_mul]
    rfl
  simp_rw [hinner]
  rw [integral_mul_const]
  rfl

/-! ## Transfer back to `EuclideanSpace ℝ (Fin 2)` -/

lemma integral_phi_sq (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (phi n x) ^ 2 = A n * A n := by
  have hmp := measurePreserving_toE
  have h : ∫ p : ℝ × ℝ, (phi n (toE p)) ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), (phi n x) ^ 2 :=
    hmp.integral_comp (toE.toHomeomorph.measurableEmbedding) (fun x => (phi n x) ^ 2)
  calc ∫ x : EuclideanSpace ℝ (Fin 2), (phi n x) ^ 2
      = ∫ p : ℝ × ℝ, (phi n (toE p)) ^ 2 := h.symm
    _ = ∫ p : ℝ × ℝ, (psi n p) ^ 2 := by simp [phi]
    _ = A n * A n := integral_psi_sq n

lemma integral_norm_fderiv_phi_sq (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n) x‖ ^ 2 = 2 * (A n * B n) := by
  have hmp := measurePreserving_toE
  have hright : ∫ p : ℝ × ℝ,
      ((deriv (fun t => psi n (t, p.2)) p.1) ^ 2 + (deriv (fun t => psi n (p.1, t)) p.2) ^ 2)
      = ∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n) x‖ ^ 2 := by
    have hfun : (fun p : ℝ × ℝ =>
        ((deriv (fun t => psi n (t, p.2)) p.1) ^ 2 + (deriv (fun t => psi n (p.1, t)) p.2) ^ 2))
        = fun p : ℝ × ℝ => ‖fderiv ℝ (phi n) (toE p)‖ ^ 2 := by
      funext p
      simpa [phi] using partial_sq_eq_norm_fderiv_sq (phi n) (phi_contDiff n) p
    rw [hfun]
    simpa [Function.comp_def] using hmp.integral_comp
      (toE.toHomeomorph.measurableEmbedding) (fun x : EuclideanSpace ℝ (Fin 2) => ‖fderiv ℝ (phi n) x‖ ^ 2)
  rw [← hright]
  have hadd : ∫ p : ℝ × ℝ,
      ((deriv (fun t => psi n (t, p.2)) p.1) ^ 2 + (deriv (fun t => psi n (p.1, t)) p.2) ^ 2)
      = (∫ p : ℝ × ℝ, (deriv (fun t => psi n (t, p.2)) p.1) ^ 2) +
        ∫ p : ℝ × ℝ, (deriv (fun t => psi n (p.1, t)) p.2) ^ 2 :=
    integral_add (integrable_deriv_psi_fst_sq n) (integrable_deriv_psi_snd_sq n)
  rw [hadd, integral_deriv_psi_fst_sq, integral_deriv_psi_snd_sq]
  ring

lemma tendsto_phi_rayleigh :
    Tendsto (fun n : ℕ =>
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n) x‖ ^ 2) /
      (∫ x : EuclideanSpace ℝ (Fin 2), (phi n x) ^ 2)) atTop (nhds (Real.pi ^ 2 / 2)) := by
  have hA : Tendsto A atTop (nhds 1) := tendsto_A
  have hB : Tendsto B atTop (nhds (Real.pi ^ 2 / 4)) := tendsto_B
  have h2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
  have hq : Tendsto (fun n : ℕ => (2 * (A n * B n)) / (A n * A n)) atTop
      (nhds (2 * (1 * (Real.pi ^ 2 / 4)) / (1 * 1))) :=
    ((h2.mul (hA.mul hB)).div (hA.mul hA) (by norm_num))
  have hEq : (fun n : ℕ =>
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n) x‖ ^ 2) /
      (∫ x : EuclideanSpace ℝ (Fin 2), (phi n x) ^ 2))
      = fun n => (2 * (A n * B n)) / (A n * A n) := by
    funext n
    rw [integral_norm_fderiv_phi_sq, integral_phi_sq]
  have hlim : (2 * (1 * (Real.pi ^ 2 / 4)) / (1 * 1)) = Real.pi ^ 2 / 2 := by ring
  rw [hlim, ← hEq] at hq
  exact hq

/-- The open unit square `(-1,1) × (-1,1)`. -/
def square : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| < 1 ∧ |x 1| < 1}

/-! ## Basic geometry of the superellipses -/

private lemma U_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : U a ⊆ U b := by
  intro x hx
  simp only [U, Set.mem_ofPred_eq] at hx ⊢
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hx0lt : |x 0| < 1 := by
    by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ |x 0| ^ a := by
      simpa using Real.rpow_le_rpow zero_le_one h (le_of_lt ha0)
    nlinarith [Real.rpow_nonneg (abs_nonneg (x 1)) a]
  have hx1lt : |x 1| < 1 := by
    by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ |x 1| ^ a := by
      simpa using Real.rpow_le_rpow zero_le_one h (le_of_lt ha0)
    nlinarith [Real.rpow_nonneg (abs_nonneg (x 0)) a]
  have h0 : |x 0| ^ b ≤ |x 0| ^ a := by
    rcases lt_or_eq_of_le (abs_nonneg (x 0)) with h | h
    · exact Real.rpow_le_rpow_of_exponent_ge h (le_of_lt hx0lt) hab
    · rw [← h]
      simp [Real.zero_rpow, ha0.ne', hb0.ne']
  have h1 : |x 1| ^ b ≤ |x 1| ^ a := by
    rcases lt_or_eq_of_le (abs_nonneg (x 1)) with h | h
    · exact Real.rpow_le_rpow_of_exponent_ge h (le_of_lt hx1lt) hab
    · rw [← h]
      simp [Real.zero_rpow, ha0.ne', hb0.ne']
  linarith

private lemma U_subset_square {a : ℝ} (ha : 2 ≤ a) : U a ⊆ square := by
  intro x hx
  simp only [U, square, Set.mem_ofPred_eq] at hx ⊢
  have ha0 : 0 < a := by linarith
  constructor
  · by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ |x 0| ^ a := by
      simpa using Real.rpow_le_rpow zero_le_one h (le_of_lt ha0)
    nlinarith [Real.rpow_nonneg (abs_nonneg (x 1)) a]
  · by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ |x 1| ^ a := by
      simpa using Real.rpow_le_rpow zero_le_one h (le_of_lt ha0)
    nlinarith [Real.rpow_nonneg (abs_nonneg (x 0)) a]

private lemma iUnion_U_max_eq_square :
    (⋃ p : ℝ, U (max p 0 + 2)) = square := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
    exact U_subset_square (by have h : 0 ≤ max p 0 := le_max_right _ _; linarith) hp
  · intro hx
    simp only [square, Set.mem_ofPred_eq] at hx
    obtain ⟨hx0, hx1⟩ := hx
    set a : ℝ := max |x 0| |x 1| with ha_def
    have ha_lt : a < 1 := by
      rw [ha_def]
      exact max_lt hx0 hx1
    have ha_neg : -1 < a := by
      have h0 : 0 ≤ a := by rw [ha_def]; positivity
      linarith
    have htend : Tendsto (fun t : ℝ => a ^ t) atTop (nhds 0) :=
      tendsto_rpow_atTop_of_base_lt_one a ha_neg ha_lt
    have hev : ∀ᶠ t : ℝ in atTop, a ^ t < 1 / 2 :=
      htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rcases eventually_atTop.mp hev with ⟨T, hT⟩
    refine Set.mem_iUnion.mpr ⟨max T 0, ?_⟩
    have hTle : T ≤ max T 0 := le_max_left _ _
    have hpow : a ^ (max T 0 + 2) < 1 / 2 := hT (max T 0 + 2) (by linarith)
    have h0 : |x 0| ^ (max T 0 + 2) ≤ a ^ (max T 0 + 2) := by
      rw [ha_def]
      exact Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) (by positivity)
    have h1 : |x 1| ^ (max T 0 + 2) ≤ a ^ (max T 0 + 2) := by
      rw [ha_def]
      exact Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) (by positivity)
    have hmax : max (max T 0) 0 = max T 0 := max_eq_left (le_max_right T 0)
    simp only [U, Set.mem_ofPred_eq, hmax]
    linarith

lemma U_isOpen {p : ℝ} (hp : 0 < p) : IsOpen (U p) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => |x 0| ^ p + |x 1| ^ p) := by
    apply Continuous.add
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).abs).rpow_const
        (fun x => Or.inr hp.le)
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).abs).rpow_const
        (fun x => Or.inr hp.le)
  have h : U p = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ^ p + |x 1| ^ p < 1} := rfl
  rw [h]
  exact isOpen_Iio.preimage hcont

lemma exists_U_superset_of_compact {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hsub : K ⊆ square) : ∃ p : ℝ, 2 ≤ p ∧ K ⊆ U p := by
  have hcover : K ⊆ ⋃ q : Set.Ici (2 : ℝ), U q.1 := by
    intro x hx
    have hx' : x ∈ square := hsub hx
    rw [← iUnion_U_max_eq_square] at hx'
    rcases Set.mem_iUnion.mp hx' with ⟨q, hq⟩
    refine Set.mem_iUnion.mpr ⟨⟨max q 0 + 2, ?_⟩, hq⟩
    have h0 : 0 ≤ max q 0 := le_max_right _ _
    show 2 ≤ max q 0 + 2
    linarith
  have hdir : Directed (· ⊆ ·) (fun q : Set.Ici (2 : ℝ) => U q.1) := by
    intro q₁ q₂
    refine ⟨⟨max q₁.1 q₂.1, ?_⟩, ?_, ?_⟩
    · exact le_trans (Set.mem_Ici.mp q₁.2) (le_max_left _ _)
    · exact U_mono (Set.mem_Ici.mp q₁.2) (le_max_left _ _)
    · exact U_mono (Set.mem_Ici.mp q₂.2) (le_max_right _ _)
  obtain ⟨q, hq⟩ := hK.elim_directed_cover (fun q : Set.Ici (2 : ℝ) => U q.1)
    (fun q => U_isOpen (by have h := Set.mem_Ici.mp q.2; linarith : (0 : ℝ) < q.1)) hcover hdir
  exact ⟨q.1, q.2, hq⟩

/-! ## Positivity of the Dirichlet energy denominator -/

lemma integral_sq_pos {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hne : φ ≠ 0) :
    0 < ∫ x : EuclideanSpace ℝ (Fin 2), (φ x) ^ 2 := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => (φ x) ^ 2) :=
    hφ.continuous.pow 2
  have hsupp2 : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 2) => (φ x) ^ 2) := by
    have h := hsupp.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    simpa [Function.comp_def] using h
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) => (φ x) ^ 2) volume :=
    hcont.integrable_of_hasCompactSupport hsupp2
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun x => sq_nonneg (φ x))) hint]
  have hsupp_eq : Function.support (fun x : EuclideanSpace ℝ (Fin 2) => (φ x) ^ 2)
      = Function.support φ := by
    ext x
    simp [Function.mem_support, sq_eq_zero_iff]
  rw [hsupp_eq]
  apply Measure.measure_pos_of_nonempty_interior
  have hopen : IsOpen (Function.support φ) := by
    have h : Function.support φ = φ ⁻¹' ({0}ᶜ : Set ℝ) := rfl
    rw [h]
    exact isOpen_compl_singleton.preimage hφ.continuous
  rw [hopen.interior_eq]
  exact Function.support_nonempty_iff.mpr hne

lemma bddBelow_lambda1_set (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    BddBelow {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ φ ≠ 0 ∧
      r = (∫ x, ‖fderiv ℝ φ x‖ ^ 2) / (∫ x, φ x ^ 2)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨φ, hφ, hsupp, hsub, hne, rfl⟩
  exact div_nonneg (integral_nonneg (fun x => sq_nonneg _))
    (integral_nonneg (fun x => sq_nonneg _))

/-! ## `lambda1 square = π²/2` -/

lemma pi_sq_div_two_le_lambda1_square : Real.pi ^ 2 / 2 ≤ lambda1 square := by
  unfold lambda1
  apply le_csInf
  · exact ⟨_, phi 2, phi_contDiff 2, phi_hasCompactSupport (by norm_num),
      phi_tsupport_subset (by norm_num), phi_ne_zero (by norm_num), rfl⟩
  · rintro r ⟨φ, hφ, hsupp, hsub, hne, rfl⟩
    have hDpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), (φ x) ^ 2 :=
      integral_sq_pos hφ hsupp hne
    rw [le_div_iff₀ hDpos]
    exact poincare_square φ hφ hsub

lemma lambda1_square_le : lambda1 square ≤ Real.pi ^ 2 / 2 := by
  unfold lambda1
  have hbdd : BddBelow {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ square ∧ φ ≠ 0 ∧
      r = (∫ x, ‖fderiv ℝ φ x‖ ^ 2) / (∫ x, φ x ^ 2)} :=
    bddBelow_lambda1_set square
  have hmem : ∀ᶠ n : ℕ in atTop,
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n) x‖ ^ 2) /
        (∫ x : EuclideanSpace ℝ (Fin 2), (phi n x) ^ 2) ∈
      {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ square ∧ φ ≠ 0 ∧
        r = (∫ x, ‖fderiv ℝ φ x‖ ^ 2) / (∫ x, φ x ^ 2)} := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact ⟨phi n, phi_contDiff n, phi_hasCompactSupport hn, phi_tsupport_subset hn,
      phi_ne_zero hn, rfl⟩
  have hle : ∀ᶠ n : ℕ in atTop,
      lambda1 square ≤ (∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n) x‖ ^ 2) /
        (∫ x : EuclideanSpace ℝ (Fin 2), (phi n x) ^ 2) := by
    filter_upwards [hmem] with n hn
    exact csInf_le hbdd hn
  exact ge_of_tendsto tendsto_phi_rayleigh hle

lemma lambda1_square_eq : lambda1 square = Real.pi ^ 2 / 2 :=
  le_antisymm lambda1_square_le pi_sq_div_two_le_lambda1_square

/-! ## Monotonicity of `lambda1` and the bump function -/

lemma lambda1_mono {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))} (h : Ω₁ ⊆ Ω₂)
    (hne : ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω₁ ∧ φ ≠ 0) :
    lambda1 Ω₂ ≤ lambda1 Ω₁ := by
  let S₁ : Set ℝ := {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω₁ ∧ φ ≠ 0 ∧
    r = (∫ x, ‖fderiv ℝ φ x‖ ^ 2) / (∫ x, φ x ^ 2)}
  let S₂ : Set ℝ := {r : ℝ | ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω₂ ∧ φ ≠ 0 ∧
    r = (∫ x, ‖fderiv ℝ φ x‖ ^ 2) / (∫ x, φ x ^ 2)}
  have hS₁ : lambda1 Ω₁ = sInf S₁ := rfl
  have hS₂ : lambda1 Ω₂ = sInf S₂ := rfl
  rw [hS₁, hS₂]
  apply le_csInf
  · obtain ⟨φ, hφ, hsupp, hsub, hne'⟩ := hne
    exact ⟨_, φ, hφ, hsupp, hsub, hne', rfl⟩
  · intro b hb
    obtain ⟨φ, hφ, hsupp, hsub, hne', rfl⟩ := hb
    exact csInf_le (bddBelow_lambda1_set Ω₂)
      ⟨φ, hφ, hsupp, hsub.trans h, hne', rfl⟩

/-- A smooth bump supported in the ball of radius `1/2` around the origin. -/
def unitBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

lemma unitBump_ne_zero : (⇑unitBump : EuclideanSpace ℝ (Fin 2) → ℝ) ≠ 0 := by
  intro h
  have h0 : unitBump 0 = 0 := by rw [h]; rfl
  have hone : unitBump 0 = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    simp [Metric.mem_closedBall, unitBump]
  linarith

lemma unitBump_tsupport_subset {p : ℝ} (hp : 2 ≤ p) :
    tsupport (⇑unitBump : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ U p := by
  intro x hx
  rw [ContDiffBump.tsupport_eq] at hx
  have hxnorm : ‖x‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm, unitBump] using hx
  have hx0 : |x 0| ≤ ‖x‖ := by
    simpa using PiLp.norm_apply_le (p := (2 : ENNReal)) x (0 : Fin 2)
  have hx1 : |x 1| ≤ ‖x‖ := by
    simpa using PiLp.norm_apply_le (p := (2 : ENNReal)) x (1 : Fin 2)
  have h0 : |x 0| ≤ 1 / 2 := le_trans hx0 hxnorm
  have h1 : |x 1| ≤ 1 / 2 := le_trans hx1 hxnorm
  have h0p : |x 0| ^ p ≤ (1 / 2 : ℝ) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h0 (by linarith)
  have h1p : |x 1| ^ p ≤ (1 / 2 : ℝ) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have hp2 : (1 / 2 : ℝ) ^ p ≤ (1 / 4 : ℝ) := by
    have h : (1 / 2 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
    have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_two]
      norm_num
    rwa [h2] at h
  have hsum : |x 0| ^ p + |x 1| ^ p ≤ 1 / 2 := by linarith
  have hlt : |x 0| ^ p + |x 1| ^ p < 1 := by linarith
  exact hlt

lemma lambda1_U_nonempty (p : ℝ) (hp : 2 ≤ p) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U p ∧ φ ≠ 0 :=
  ⟨⇑unitBump, ContDiffBump.contDiff unitBump,
    ContDiffBump.hasCompactSupport unitBump, unitBump_tsupport_subset hp, unitBump_ne_zero⟩

lemma pi_sq_div_two_le_lambda1_U {p : ℝ} (hp : 2 ≤ p) :
    Real.pi ^ 2 / 2 ≤ lambda1 (U p) := by
  rw [← lambda1_square_eq]
  exact lambda1_mono (U_subset_square hp) (lambda1_U_nonempty p hp)

/-! ## The upper bound along `atTop` -/

lemma lambda1_U_lt_of_gt {b : ℝ} (hb : Real.pi ^ 2 / 2 < b) :
    ∀ᶠ p : ℝ in atTop, lambda1 (U p) < b := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n) x‖ ^ 2) /
        (∫ x : EuclideanSpace ℝ (Fin 2), (phi n x) ^ 2) < b :=
    tendsto_phi_rayleigh.eventually (Iio_mem_nhds hb)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hev
  let n' : ℕ := max n 2
  have hn' : (∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n') x‖ ^ 2) /
      (∫ x : EuclideanSpace ℝ (Fin 2), (phi n' x) ^ 2) < b :=
    hn n' (le_max_left _ _)
  have hn'2 : 2 ≤ n' := le_max_right _ _
  obtain ⟨p₀, hp₀2, hp₀sub⟩ := exists_U_superset_of_compact
    (phi_hasCompactSupport hn'2).isCompact (phi_tsupport_subset hn'2)
  have hle : lambda1 (U p₀) ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (phi n') x‖ ^ 2) /
        (∫ x : EuclideanSpace ℝ (Fin 2), (phi n' x) ^ 2) := by
    exact csInf_le (bddBelow_lambda1_set (U p₀))
      ⟨phi n', phi_contDiff n', phi_hasCompactSupport hn'2, hp₀sub,
        phi_ne_zero hn'2, rfl⟩
  filter_upwards [eventually_ge_atTop (max p₀ 2)] with p hp
  have hpp₀ : p₀ ≤ p := le_trans (le_max_left _ _) hp
  have hp2 : 2 ≤ p := le_trans (le_max_right _ _) hp
  have hmono : lambda1 (U p) ≤ lambda1 (U p₀) :=
    lambda1_mono (U_mono hp₀2 hpp₀)
      ⟨phi n', phi_contDiff n', phi_hasCompactSupport hn'2, hp₀sub, phi_ne_zero hn'2⟩
  linarith

theorem lambda1_U_tendsto_aux :
    Tendsto (fun p : ℝ => lambda1 (U p)) atTop (nhds (Real.pi ^ 2 / 2)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    exact lt_of_lt_of_le hb (pi_sq_div_two_le_lambda1_U hp)
  · intro b hb
    exact lambda1_U_lt_of_gt hb

end OpenProblems.QEDE005

theorem solution :
    Filter.Tendsto (fun p : ℝ => OpenProblems.QEDE005.lambda1 (OpenProblems.QEDE005.U p))
      Filter.atTop (nhds (Real.pi ^ 2 / 2)) :=
  OpenProblems.QEDE005.lambda1_U_tendsto_aux
