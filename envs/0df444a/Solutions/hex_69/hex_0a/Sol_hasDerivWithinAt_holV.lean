-- Prove2me | solution 1 for hasDerivWithinAt_holV
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:36.55033+00:00
-- url     : https://prove2.me/submissions/b502a69f-da15-4116-bb87-1f27f910104b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_e8.hex_bf.Thm_coefAng_eq
public import Theorems.hex_01.hex_8b.Thm_coefOf_sub
public import Theorems.hex_d5.hex_31.Thm_norm_coefOf_le
public import Theorems.hex_8d.hex_43.Thm_continuous_coefOf
public import Theorems.hex_ec.hex_6b.Thm_continuous_dMix
public import Theorems.hex_8d.hex_0a.Thm_dAng_unif_deriv
public import Theorems.hex_25.hex_2b.Thm_holW_sub_holW
public import Theorems.hex_13.hex_3d.Thm_norm_duhamel_integrand_le
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_8d.hex_0f.Thm_continuousOn_holW
public import Theorems.hex_47.hex_38.Thm_continuous_coefAng
public import Theorems.hex_f4.hex_33.Thm_holU_mem_unitary
public import Theorems.hex_73.hex_ea.Thm_norm_holW_sub_le
public import Theorems.hex_0f.hex_d0.Thm_seg_mem_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (holV G k) (holV G k r * ∫ t in (0 : ℝ)..(2 * π),
      star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t) (Ico 0 1) r := by
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have hpi := Real.pi_pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (continuous_dMix hG hr).continuousOn
  set L := 2 * |k| * (1 + |M|) with hL
  have hL0 : 0 ≤ L := by positivity
  set ε₁ := min 1 (c / (8 * π * (|k| + 1))) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min one_pos (by positivity)
  obtain ⟨δ, hδ, hδh⟩ := dAng_unif_deriv hG hr hε₁pos
  set δ₂ := c / (8 * π ^ 2 * (L ^ 2 + 1)) with hδ₂
  have hδ₂pos : 0 < δ₂ := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds r (lt_min hδ hδ₂pos))]
    with s hs hsb
  rw [mem_ball, Real.dist_eq] at hsb
  have hsδ : |s - r| < δ := lt_of_lt_of_le hsb (min_le_left _ _)
  have hsδ₂ : |s - r| < δ₂ := lt_of_lt_of_le hsb (min_le_right _ _)
  have hVu := (holU_mem_unitary k isOpen_ball hG seg_mem_ball hr (circ_mem_ball hr)).1
  -- pointwise bounds
  have hdA : ∀ t ∈ Icc 0 (2 * π), ‖dAng G s t - dAng G r t - (s - r) * dMix G r t‖ ≤
      ε₁ * |s - r| := fun t ht => hδh s hs hsδ t ht
  have hdA' : ∀ t ∈ Icc 0 (2 * π), ‖dAng G s t - dAng G r t‖ ≤ (1 + |M|) * |s - r| := by
    intro t ht
    have h1 := hdA t ht
    have h2 : ‖((s : ℂ) - r) * dMix G r t‖ ≤ |s - r| * |M| := by
      rw [norm_mul, show ((s : ℂ) - r) = ((s - r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
      gcongr
      exact (hM t ht).trans (le_abs_self _)
    have h3 := norm_add_le (dAng G s t - dAng G r t - (s - r) * dMix G r t) ((s - r) * dMix G r t)
    rw [sub_add_cancel] at h3
    have : ε₁ ≤ 1 := min_le_left _ _
    nlinarith [abs_nonneg (s - r)]
  have hW : ∀ t ∈ Icc 0 (2 * π), ‖holW G k s t - holW G k r t‖ ≤ L * |s - r| * (2 * π) := by
    intro t ht
    refine (norm_holW_sub_le hG hr hs (ε := L * |s - r|) (fun θ hθ => ?_) ht).trans ?_
    · rw [coefAng_eq, coefAng_eq, coefOf_sub]
      refine (norm_coefOf_le k _).trans ?_
      rw [hL, mul_assoc (2 * |k|)]
      gcongr
      exact hdA' θ hθ
    · gcongr; exact ht.2
  have hpt : ∀ t ∈ Icc 0 (2 * π),
      ‖star (holW G k r t) * (coefAng G k s t - coefAng G k r t) * holW G k s t -
        (s - r : ℂ) • (star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t)‖ ≤
      (2 * |k| * ε₁ + L ^ 2 * (2 * π) * |s - r|) * |s - r| := by
    intro t ht
    refine (norm_duhamel_integrand_le k hG hr ht).trans ?_
    have e1 : 2 * |k| * ‖dAng G s t - dAng G r t - (s - r) * dMix G r t‖ ≤
        2 * |k| * (ε₁ * |s - r|) := by gcongr; exact hdA t ht
    have e2 : 2 * |k| * ‖dAng G s t - dAng G r t‖ * ‖holW G k s t - holW G k r t‖ ≤
        (L * |s - r|) * (L * |s - r| * (2 * π)) := by
      have a1 : 2 * |k| * ‖dAng G s t - dAng G r t‖ ≤ L * |s - r| := by
        rw [hL, mul_assoc (2 * |k|)]; gcongr; exact hdA' t ht
      exact mul_le_mul a1 (hW t ht) (norm_nonneg _) (by positivity)
    nlinarith [e1, e2]
  -- Duhamel at θ = 2π
  have hD := holW_sub_holW k hG hr hs ⟨two_pi_pos.le, le_rfl⟩
  have hint1 : IntervalIntegrable (fun t => star (holW G k r t) *
      (coefAng G k s t - coefAng G k r t) * holW G k s t) volume 0 (2 * π) := by
    have hWr := continuousOn_holW k hG hr
    have hWs := continuousOn_holW k hG hs
    have hCs := (continuous_coefAng k isOpen_ball hG (circ_mem_ball hs)).continuousOn
      (s := Icc 0 (2 * π))
    have hCr := (continuous_coefAng k isOpen_ball hG (circ_mem_ball hr)).continuousOn
      (s := Icc 0 (2 * π))
    exact (((continuous_star.comp_continuousOn hWr).mul (hCs.sub hCr)).mul hWs
      ).intervalIntegrable_of_Icc two_pi_pos.le
  have hc2 : ContinuousOn (fun t => star (holW G k r t) * coefOf k (dMix G r t) *
      holW G k r t) (Icc 0 (2 * π)) := by
    have hWr := continuousOn_holW k hG hr
    exact ((continuous_star.comp_continuousOn hWr).mul
      ((continuous_coefOf k).comp (continuous_dMix hG hr)).continuousOn).mul hWr
  have hexpr : holV G k s - holV G k r - (s - r) • (holV G k r * ∫ t in (0 : ℝ)..(2 * π),
      star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t) =
      holV G k r * ∫ t in (0 : ℝ)..(2 * π),
        (star (holW G k r t) * (coefAng G k s t - coefAng G k r t) * holW G k s t -
        (s - r : ℂ) • (star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t)) := by
    have hint3 : IntervalIntegrable (fun t => ((s : ℂ) - r) • (star (holW G k r t) *
        coefOf k (dMix G r t) * holW G k r t)) volume 0 (2 * π) :=
      (hc2.const_smul ((s : ℂ) - r)).intervalIntegrable_of_Icc two_pi_pos.le
    rw [intervalIntegral.integral_sub hint1 hint3, intervalIntegral.integral_smul,
      mul_sub, holV, holV, hD, mul_smul_comm]
    simp only [← Complex.ofReal_sub, Complex.real_smul]
    congr 2
  rw [hexpr, CStarRing.norm_mem_unitary_mul _ hVu, Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
    (2 * |k| * ε₁ + L ^ 2 * (2 * π) * |s - r|) * |s - r|) fun t ht => hpt t ?_).trans ?_
  · rw [uIoc_of_le two_pi_pos.le] at ht
    exact Ioc_subset_Icc_self ht
  rw [sub_zero, abs_of_pos two_pi_pos]
  clear_value L ε₁ δ₂
  have k1 : 2 * |k| * ε₁ * (2 * π) ≤ c / 2 := by
    have : ε₁ ≤ c / (8 * π * (|k| + 1)) := hε₁ ▸ min_le_right _ _
    calc 2 * |k| * ε₁ * (2 * π) ≤ 2 * |k| * (c / (8 * π * (|k| + 1))) * (2 * π) := by gcongr
      _ = c / 2 * (|k| / (|k| + 1)) := by field_simp; ring
      _ ≤ c / 2 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  have k2 : L ^ 2 * (2 * π) * |s - r| * (2 * π) ≤ c / 2 := by
    calc L ^ 2 * (2 * π) * |s - r| * (2 * π) ≤ L ^ 2 * (2 * π) * δ₂ * (2 * π) := by
          gcongr
      _ = c / 2 * (L ^ 2 / (L ^ 2 + 1)) := by rw [hδ₂]; field_simp; ring
      _ ≤ c / 2 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  calc (2 * |k| * ε₁ + L ^ 2 * (2 * π) * |s - r|) * |s - r| * (2 * π)
      = (2 * |k| * ε₁ * (2 * π) + L ^ 2 * (2 * π) * |s - r| * (2 * π)) * |s - r| := by ring
    _ ≤ (c / 2 + c / 2) * |s - r| :=
        mul_le_mul_of_nonneg_right (add_le_add k1 k2) (abs_nonneg _)
    _ = c * ‖s - r‖ := by rw [Real.norm_eq_abs]; ring
