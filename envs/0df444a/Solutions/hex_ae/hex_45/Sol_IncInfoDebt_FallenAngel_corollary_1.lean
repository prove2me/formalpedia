-- Prove2me | solution 1 for IncInfoDebt.FallenAngel.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:51:02.45288+00:00
-- url     : https://prove2.me/submissions/ed954a13-2037-4820-bde9-f274a0dd96da

import Mathlib
import Definitions.hex_08.hex_2e.Def_IncInfoDebt_FallenAngel_Model

namespace IncInfoDebt.FallenAngel
open MeasureTheory Set Filter Topology

lemma gauss_int_Ioi (s c : ℝ) (hs : 0 < s) :
    ∫ y in Ioi (0:ℝ), Real.exp (-(1 / (2 * s ^ 2)) * (y - c) ^ 2)
      = s * ∫ z in Iic (c / s), Real.exp (-z ^ 2 / 2) := by
  have h1 : ∫ y in Ioi (0:ℝ), Real.exp (-(1 / (2 * s ^ 2)) * (y - c) ^ 2)
      = ∫ y in Ioi (-c), Real.exp (-(1 / (2 * s ^ 2)) * y ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    rw [← integral_sub_right_eq_self
      (Set.indicator (Ioi (-c)) (fun y => Real.exp (-(1 / (2 * s ^ 2)) * y ^ 2))) c]
    congr 1; ext y
    simp only [indicator, mem_Ioi]
    by_cases h : 0 < y
    · rw [if_pos h, if_pos (by linarith)]
    · rw [if_neg h, if_neg (by linarith)]
  have h2 := integral_comp_mul_left_Ioi' (fun x => Real.exp (-(1 / (2 * s ^ 2)) * x ^ 2)) (-c / s) hs
  have h3 : s * (-c / s) = -c := by field_simp
  rw [h3] at h2
  rw [h1, ← h2]
  have h4 : ∀ z : ℝ, Real.exp (-(1 / (2 * s ^ 2)) * (s * z) ^ 2) = Real.exp (-z ^ 2 / 2) := by
    intro z; congr 1; field_simp
  simp_rw [h4]
  have h5 := integral_comp_neg_Iic (c / s) (fun z => Real.exp (-z ^ 2 / 2))
  simp only [neg_sq] at h5
  rw [h5, neg_div]
  simp [smul_eq_mul]



lemma gauss_integrable (s c : ℝ) (hs : 0 < s) :
    Integrable (fun y : ℝ => Real.exp (-(1 / (2 * s ^ 2)) * (y - c) ^ 2)) := by
  have := (integrable_exp_neg_mul_sq (b := 1 / (2 * s ^ 2)) (by positivity)).comp_sub_right c
  exact this

lemma freeDensity_eq (σ m L x y : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    freeDensity σ m L x y = 1 / Real.sqrt (2 * Real.pi) / Real.sqrt (σ ^ 2 * L) *
      Real.exp (-(1 / (2 * Real.sqrt (σ ^ 2 * L) ^ 2)) * (y - (x + m * L)) ^ 2) := by
  unfold freeDensity
  have h1 : Real.sqrt (2 * Real.pi * σ ^ 2 * L) = Real.sqrt (2 * Real.pi) * Real.sqrt (σ ^ 2 * L) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have h2 : Real.sqrt (σ ^ 2 * L) ^ 2 = σ ^ 2 * L := Real.sq_sqrt (by positivity)
  rw [h1, h2, div_div]
  congr 2
  · ring

lemma int_free (σ m L x : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    ∫ y in Ioi (0:ℝ), freeDensity σ m L x y = N ((x + m * L) / Real.sqrt (σ ^ 2 * L)) := by
  have hs : 0 < Real.sqrt (σ ^ 2 * L) := Real.sqrt_pos.2 (by positivity)
  simp_rw [freeDensity_eq σ m L x _ hσ hL]
  rw [integral_const_mul, gauss_int_Ioi _ _ hs]
  unfold N BlackScholesModel.stdNormalCDF
  field_simp

lemma intble_free (σ m L x : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    IntegrableOn (fun y => freeDensity σ m L x y) (Ioi (0:ℝ)) := by
  have hs : 0 < Real.sqrt (σ ^ 2 * L) := Real.sqrt_pos.2 (by positivity)
  simp_rw [freeDensity_eq σ m L x _ hσ hL]
  exact ((gauss_integrable _ _ hs).const_mul _).integrableOn

lemma kernel_pos (σ m L a y : ℝ) (hσ : 0 < σ) (hL : 0 < L) (ha : 0 < a) (hy : 0 < y) :
    0 < killedKernel σ m L a y := by
  unfold killedKernel freeDensity
  have key : Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - a - m * L) ^ 2) =
      Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2) * Real.exp (-(2 * a * m / σ ^ 2))
        * Real.exp (2 * a * y / (σ ^ 2 * L)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [key]
  have h1 : 1 < Real.exp (2 * a * y / (σ ^ 2 * L)) := Real.one_lt_exp_iff.2 (by positivity)
  have hK : 0 < 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) := by positivity
  have hE := Real.exp_pos (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2)
  have hF := Real.exp_pos (-(2 * a * m / σ ^ 2))
  have : 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
      (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2) * Real.exp (-(2 * a * m / σ ^ 2)) *
        Real.exp (2 * a * y / (σ ^ 2 * L))) -
      Real.exp (-(2 * a * m / σ ^ 2)) * (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
        Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2)) =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) * Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2)
        * Real.exp (-(2 * a * m / σ ^ 2))) * (Real.exp (2 * a * y / (σ ^ 2 * L)) - 1) := by ring
  simp only [neg_neg, sub_neg_eq_add] at *
  rw [this]
  apply mul_pos (by positivity) (by linarith)

theorem lemma_1_aux (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    (∫ y in Set.Ioi (0 : ℝ), killedDensity σ m L a y) = survival σ m L a ∧
    0 < survival σ m L a := by
  obtain ⟨hσ, hL⟩ := hP
  have hEq : ∫ y in Set.Ioi (0 : ℝ), killedDensity σ m L a y
      = ∫ y in Set.Ioi (0 : ℝ), killedKernel σ m L a y := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    simp only [killedDensity]
    rw [if_pos ⟨hy, ha⟩]
  have hInt : ∫ y in Set.Ioi (0 : ℝ), killedKernel σ m L a y = survival σ m L a := by
    unfold killedKernel
    rw [integral_sub (intble_free σ m L a hσ hL) ((intble_free σ m L (-a) hσ hL).const_mul _),
      integral_const_mul, int_free σ m L a hσ hL, int_free σ m L (-a) hσ hL]
    unfold survival
    rw [if_pos ha]
  have hpos : 0 < ∫ y in Set.Ioi (0 : ℝ), killedKernel σ m L a y := by
    have hint : IntegrableOn (fun y => killedKernel σ m L a y) (Ioi (0:ℝ)) :=
      (intble_free σ m L a hσ hL).sub ((intble_free σ m L (-a) hσ hL).const_mul _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support (fun y => killedKernel σ m L a y) ∩ Ioi 0 = Ioi 0 := by
        ext y; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h => h.2, fun h => ⟨(kernel_pos σ m L a y hσ hL ha h).ne', h⟩⟩
      show 0 < volume (Function.support (fun y => killedKernel σ m L a y) ∩ Ioi 0)
      rw [this]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact (kernel_pos σ m L a y hσ hL ha hy).le
    · exact hint
  exact ⟨hEq.trans hInt, hInt ▸ hpos⟩

lemma gf_int : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
  have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only; congr 1; ring

lemma gf_total : ∫ z : ℝ, Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  have := integral_gaussian (1 / 2)
  have h2 : (fun z : ℝ => Real.exp (-z ^ 2 / 2)) = fun z => Real.exp (-(1 / 2) * z ^ 2) := by
    ext z; congr 1; ring
  rw [h2, this]; congr 1; field_simp

lemma N_def (x : ℝ) : N x = (1 / Real.sqrt (2 * Real.pi)) * ∫ z in Iic x, Real.exp (-z ^ 2 / 2) := rfl

lemma N_add_neg (x : ℝ) : N x + N (-x) = 1 := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h1 : ∫ z in Iic (-x), Real.exp (-z ^ 2 / 2) = ∫ z in Ioi x, Real.exp (-z ^ 2 / 2) := by
    have := integral_comp_neg_Ioi x (fun z : ℝ => Real.exp (-z ^ 2 / 2))
    simp only [neg_sq] at this
    exact this.symm
  have h2 := intervalIntegral.integral_Iic_add_Ioi (f := fun z : ℝ => Real.exp (-z ^ 2 / 2)) (b := x)
    gf_int.integrableOn gf_int.integrableOn
  rw [gf_total] at h2
  rw [N_def, N_def, h1, ← mul_add, h2]
  field_simp

lemma N_nonneg (x : ℝ) : 0 ≤ N x := by
  rw [N_def]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Iic fun z _ => (Real.exp_pos _).le)

lemma N_le_one (x : ℝ) : N x ≤ 1 := by
  have := N_add_neg x; have := N_nonneg (-x); linarith

lemma N_zero : N 0 = 1 / 2 := by
  have := N_add_neg 0; simp at this; linarith

lemma N_hasDerivAt (x : ℝ) :
    HasDerivAt N (1 / Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2)) x := by
  have hc : Continuous (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by fun_prop
  have h := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h2 := (h.const_mul (1 / Real.sqrt (2 * Real.pi))).const_add (N 0)
  have hfun : N = fun y => N 0 + 1 / Real.sqrt (2 * Real.pi) * ∫ z in (0:ℝ)..y, Real.exp (-z ^ 2 / 2) := by
    funext y
    have := intervalIntegral.integral_Iic_sub_Iic (f := fun z : ℝ => Real.exp (-z ^ 2 / 2))
      (μ := volume) (a := 0) (b := y) gf_int.integrableOn gf_int.integrableOn
    rw [N_def y, N_def 0, ← this]; ring
  rw [hfun]; exact h2

lemma N_continuous : Continuous N := continuous_iff_continuousAt.2 fun x => (N_hasDerivAt x).continuousAt

lemma N_tail (t : ℝ) (ht : 0 ≤ t) : N (-t) ≤ Real.exp (-t ^ 2 / 2) := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h1 : ∫ z in Iic (-t), Real.exp (-z ^ 2 / 2) = ∫ z in Ioi t, Real.exp (-z ^ 2 / 2) := by
    have := integral_comp_neg_Ioi t (fun z : ℝ => Real.exp (-z ^ 2 / 2))
    simp only [neg_sq] at this
    exact this.symm
  have hint : Integrable (fun z : ℝ => Real.exp (-t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2)) :=
    (gf_int.comp_sub_right t).const_mul _
  have h2 : ∫ z in Ioi t, Real.exp (-z ^ 2 / 2) ≤
      ∫ z in Ioi t, Real.exp (-t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2) := by
    refine setIntegral_mono_on gf_int.integrableOn hint.integrableOn measurableSet_Ioi ?_
    intro z hz
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : t < z := hz
    nlinarith
  have h3 : ∫ z in Ioi t, Real.exp (-t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2) ≤
      ∫ z : ℝ, Real.exp (-t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2) :=
    setIntegral_le_integral hint (Eventually.of_forall fun z => by positivity)
  have h4 : ∫ z : ℝ, Real.exp (-t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2) =
      Real.exp (-t ^ 2 / 2) * Real.sqrt (2 * Real.pi) := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℝ => Real.exp (-z ^ 2 / 2)) t, gf_total]
  rw [N_def, h1]
  calc 1 / Real.sqrt (2 * Real.pi) * ∫ z in Ioi t, Real.exp (-z ^ 2 / 2)
      ≤ 1 / Real.sqrt (2 * Real.pi) * (Real.exp (-t ^ 2 / 2) * Real.sqrt (2 * Real.pi)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = _ := by field_simp


lemma tm (s : ℝ) : Tendsto (fun x : ℝ => x ^ s * Real.exp (-(1 / 2) * x ^ 2)) atTop (𝓝 0) := by
  have := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) (by norm_num) s).mono_left
    (atTop_le_cocompact (α := ℝ))
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_nonneg hx]

lemma uN_integrable : IntegrableOn (fun u : ℝ => u * N (-u)) (Ioi 0) := by
  have h1 : Integrable (fun u : ℝ => u * Real.exp (-(1 / 2) * u ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  refine Integrable.mono' h1.integrableOn ?_ ?_
  · exact (continuous_id.mul (N_continuous.comp continuous_neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu'.le (N_nonneg _))]
    have := N_tail u hu'.le
    have e : Real.exp (-u ^ 2 / 2) = Real.exp (-(1 / 2) * u ^ 2) := by congr 1; ring
    rw [e] at this
    exact mul_le_mul_of_nonneg_left this hu'.le

lemma uN_integral : ∫ u in Ioi (0:ℝ), u * N (-u) = 1 / 4 := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / Real.sqrt (2 * Real.pi) := ⟨_, rfl⟩
  have hND : ∀ x, HasDerivAt N (c * Real.exp (-x ^ 2 / 2)) x := fun x => hc ▸ N_hasDerivAt x
  let F : ℝ → ℝ := fun u => u ^ 2 / 2 * N (-u) - u * (c * Real.exp (-u ^ 2 / 2)) / 2 + N u / 2
  have hder : ∀ x : ℝ, HasDerivAt F (x * N (-x)) x := by
    intro x
    have hN1 : HasDerivAt (fun u => N (-u)) (-(c * Real.exp (-(-x) ^ 2 / 2))) x := by
      have := (hND (-x)).comp x (hasDerivAt_neg x)
      exact this.congr_deriv (by ring)
    have hE : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * (-x)) x := by
      have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg).div_const 2
        exact this.congr_deriv (by simp; ring)
      exact h1.exp
    have h2 := ((hasDerivAt_pow 2 x).div_const 2).mul hN1
    have h3 := ((hasDerivAt_id x).mul (hE.const_mul c)).div_const 2
    have h4 := (hND x).div_const 2
    have := (h2.sub h3).add h4
    refine this.congr_deriv ?_
    simp only [neg_sq, id]
    push_cast
    ring
  have hlim : Tendsto F atTop (𝓝 (1 / 2)) := by
    have t1 : Tendsto (fun u : ℝ => u ^ 2 / 2 * N (-u)) atTop (𝓝 0) := by
      have := tm 2
      have h0 := (this.div_const 2)
      simp only [zero_div] at h0
      refine squeeze_zero' ?_ ?_ h0
      · filter_upwards [eventually_ge_atTop 0] with u hu
        exact mul_nonneg (by positivity) (N_nonneg _)
      · filter_upwards [eventually_ge_atTop 0] with u hu
        have := N_tail u hu
        have e : Real.exp (-u ^ 2 / 2) = Real.exp (-(1 / 2) * u ^ 2) := by congr 1; ring
        rw [e] at this
        have h5 : u ^ (2:ℝ) = u ^ 2 := by norm_cast
        rw [h5]
        calc u ^ 2 / 2 * N (-u) ≤ u ^ 2 / 2 * Real.exp (-(1 / 2) * u ^ 2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    have t2 : Tendsto (fun u : ℝ => u * (c * Real.exp (-u ^ 2 / 2)) / 2) atTop (𝓝 0) := by
      have := tm 1
      have h0 := (this.const_mul (c / 2))
      simp only [mul_zero] at h0
      refine h0.congr (fun u => ?_)
      simp only [Real.rpow_one]
      have e : Real.exp (-u ^ 2 / 2) = Real.exp (-(1 / 2) * u ^ 2) := by congr 1; ring
      rw [e]; ring
    have t3 : Tendsto (fun u : ℝ => N u / 2) atTop (𝓝 (1 / 2)) := by
      have : Tendsto (fun u : ℝ => N (-u)) atTop (𝓝 0) := by
        have := tm 0
        refine squeeze_zero' ?_ ?_ this
        · exact Eventually.of_forall fun u => N_nonneg _
        · filter_upwards [eventually_ge_atTop 0] with u hu
          have := N_tail u hu
          have e : Real.exp (-u ^ 2 / 2) = Real.exp (-(1 / 2) * u ^ 2) := by congr 1; ring
          rw [e] at this
          simpa using this
      have h1 : Tendsto (fun u : ℝ => (1 - N (-u)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
        (tendsto_const_nhds.sub this).div_const 2
      refine (h1.congr (fun u => ?_)).trans_eq (by norm_num)
      have := N_add_neg u; congr 1; linarith
    have := (t1.sub t2).add t3
    simpa using this
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := fun u => u * N (-u)) (a := 0)
    (hder 0).continuousAt.continuousWithinAt (fun x _ => hder x) uN_integrable hlim
  rw [key]
  simp only [F, N_zero]
  norm_num


lemma Ebound (M δ u : ℝ) (hδ : |δ| ≤ M) (hu : 0 ≤ u) :
    N (-(u + δ)) + Real.exp (-2 * u * δ) * N (δ - u) ≤
      ((1 + Real.exp (16 * M ^ 2)) + (1 + Real.exp (4 * M ^ 2)) * Real.exp (M ^ 2 / 4)) *
        Real.exp (-(1 / 16) * u ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hδ
  have hd1 : -M ≤ δ := (abs_le.1 hδ).1
  have hd2 : δ ≤ M := (abs_le.1 hδ).2
  have hE : 0 < Real.exp (-(1 / 16) * u ^ 2) := Real.exp_pos _
  have hC1 : 0 ≤ Real.exp (16 * M ^ 2) := (Real.exp_pos _).le
  have hC2 : 0 ≤ (1 + Real.exp (4 * M ^ 2)) * Real.exp (M ^ 2 / 4) := by positivity
  rcases le_or_gt (2 * M) u with h | h
  · have hx1 : u / 2 ≤ u + δ := by linarith
    have hx2 : u / 2 ≤ u - δ := by linarith
    have n1 : N (-(u + δ)) ≤ Real.exp (-(1 / 16) * u ^ 2) := by
      refine (N_tail _ (by linarith)).trans (Real.exp_le_exp.2 ?_)
      nlinarith
    have n2 : N (δ - u) ≤ Real.exp (-(u / 2) ^ 2 / 2) := by
      have := N_tail (u - δ) (by linarith)
      rw [show -(u - δ) = δ - u by ring] at this
      refine this.trans (Real.exp_le_exp.2 ?_)
      nlinarith
    have e1 : Real.exp (-2 * u * δ) ≤ Real.exp (2 * u * M) := Real.exp_le_exp.2 (by nlinarith)
    have e2 : Real.exp (2 * u * M) * Real.exp (-(u / 2) ^ 2 / 2) ≤
        Real.exp (16 * M ^ 2) * Real.exp (-(1 / 16) * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg (u / 4 - 4 * M)]
    have : Real.exp (-2 * u * δ) * N (δ - u) ≤ Real.exp (16 * M ^ 2) * Real.exp (-(1 / 16) * u ^ 2) :=
      calc _ ≤ Real.exp (2 * u * M) * Real.exp (-(u / 2) ^ 2 / 2) :=
            mul_le_mul e1 n2 (N_nonneg _) (Real.exp_pos _).le
        _ ≤ _ := e2
    nlinarith
  · have n1 := N_le_one (-(u + δ))
    have n2 := N_le_one (δ - u)
    have e1 : Real.exp (-2 * u * δ) ≤ Real.exp (4 * M ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    have e3 : Real.exp (M ^ 2 / 4) * Real.exp (-(1 / 16) * u ^ 2) ≥ 1 := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    have : N (-(u + δ)) + Real.exp (-2 * u * δ) * N (δ - u) ≤ 1 + Real.exp (4 * M ^ 2) := by
      have := mul_le_mul e1 n2 (N_nonneg _) (Real.exp_pos _).le
      linarith
    have h5 : 1 + Real.exp (4 * M ^ 2) ≤ (1 + Real.exp (4 * M ^ 2)) *
        (Real.exp (M ^ 2 / 4) * Real.exp (-(1 / 16) * u ^ 2)) := by
      have : 0 < 1 + Real.exp (4 * M ^ 2) := by positivity
      nlinarith
    have h6 : 0 ≤ (1 + Real.exp (16 * M ^ 2)) * Real.exp (-(1 / 16) * u ^ 2) := by positivity
    nlinarith

lemma exp_quad_bound (v b c : ℝ) (hv : 0 < v) (y : ℝ) :
    Real.exp (-(1 / (2 * v)) * (y + b) ^ 2) * Real.exp (c * y) ≤ Real.exp (c ^ 2 * v / 2 - c * b) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have : c ^ 2 * v / 2 - c * b - (-(1 / (2 * v)) * (y + b) ^ 2 + c * y) =
      (y + b - v * c) ^ 2 / (2 * v) := by field_simp; ring
  have h2 : 0 ≤ (y + b - v * c) ^ 2 / (2 * v) := by positivity
  linarith


noncomputable def Gf (σ m L a y : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
    Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2) *
    Real.exp (-(2 * a * m / σ ^ 2)) * (Real.exp (2 * a * y / (σ ^ 2 * L)) - 1) / survival σ m L a

lemma kernel_eq (σ m L a y : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    killedKernel σ m L a y = 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
    Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2) *
    Real.exp (-(2 * a * m / σ ^ 2)) * (Real.exp (2 * a * y / (σ ^ 2 * L)) - 1) := by
  unfold killedKernel freeDensity
  have key : Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - a - m * L) ^ 2) =
      Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2) * Real.exp (-(2 * a * m / σ ^ 2))
        * Real.exp (2 * a * y / (σ ^ 2 * L)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [key]; ring

lemma cond_eq_G (σ m L a y : ℝ) (hP : Standing σ L) (ha : 0 < a) (hy : 0 ≤ y) :
    condDensity σ m L a y = Gf σ m L a y := by
  obtain ⟨hσ, hL⟩ := hP
  unfold condDensity Gf
  rcases hy.eq_or_lt with h | h
  · subst h; simp [killedDensity]
  · simp only [killedDensity]
    rw [if_pos ⟨h, ha⟩, kernel_eq σ m L a y hσ hL]

lemma S0_pos (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) : 0 < survival σ m L a :=
  (lemma_1_aux σ m L a hP ha).2

lemma Gf_nonneg (σ m L a y : ℝ) (hP : Standing σ L) (ha : 0 < a) (hy : 0 ≤ y) :
    0 ≤ Gf σ m L a y := by
  rw [← cond_eq_G σ m L a y hP ha hy]
  unfold condDensity
  have := S0_pos σ m L a hP ha
  apply div_nonneg _ this.le
  unfold killedDensity
  split_ifs with h
  · exact (kernel_pos σ m L a y hP.1 hP.2 ha h.1).le
  · exact le_refl _

lemma Gf_le (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    ∃ Cg : ℝ, ∀ y : ℝ, 0 ≤ y → Gf σ m L a y ≤ Cg * y := by
  obtain ⟨hσ, hL⟩ := hP
  have hS := S0_pos σ m L a ⟨hσ, hL⟩ ha
  set v := σ ^ 2 * L with hv
  have hv0 : 0 < v := by positivity
  set c := 2 * a / v with hc
  have hc0 : 0 < c := by positivity
  set K' := 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) * Real.exp (-(2 * a * m / σ ^ 2)) / survival σ m L a
    with hK'
  have hK0 : 0 ≤ K' := by positivity
  refine ⟨K' * c * Real.exp (c ^ 2 * v / 2 - c * (a - m * L)), fun y hy => ?_⟩
  have hG : Gf σ m L a y = K' * (Real.exp (-(1 / (2 * v)) * (y + (a - m * L)) ^ 2) *
      (Real.exp (c * y) - 1)) := by
    unfold Gf
    have e1 : 2 * σ ^ 2 * L = 2 * v := by rw [hv]; ring
    have e2 : 2 * a * y / (σ ^ 2 * L) = c * y := by rw [hc, hv]; ring
    have e3 : (y - -a - m * L) = y + (a - m * L) := by ring
    rw [e1, e2, e3, hK']; ring
  rw [hG]
  have h1 : Real.exp (c * y) - 1 ≤ c * y * Real.exp (c * y) := by
    have h1 : -(c * y) + 1 ≤ Real.exp (-(c * y)) := Real.add_one_le_exp _
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (c * y)).le
    rw [← Real.exp_add] at h2
    simp at h2
    nlinarith
  have h2 := exp_quad_bound v (a - m * L) c hv0 y
  have hE := Real.exp_pos (-(1 / (2 * v)) * (y + (a - m * L)) ^ 2)
  have h3 : Real.exp (-(1 / (2 * v)) * (y + (a - m * L)) ^ 2) * (Real.exp (c * y) - 1) ≤
      c * y * Real.exp (c ^ 2 * v / 2 - c * (a - m * L)) := by
    calc _ ≤ Real.exp (-(1 / (2 * v)) * (y + (a - m * L)) ^ 2) * (c * y * Real.exp (c * y)) :=
          mul_le_mul_of_nonneg_left h1 hE.le
      _ = (c * y) * (Real.exp (-(1 / (2 * v)) * (y + (a - m * L)) ^ 2) * Real.exp (c * y)) := by ring
      _ ≤ (c * y) * Real.exp (c ^ 2 * v / 2 - c * (a - m * L)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  calc K' * (_) ≤ K' * (c * y * Real.exp (c ^ 2 * v / 2 - c * (a - m * L))) :=
        mul_le_mul_of_nonneg_left h3 hK0
    _ = _ := by ring

lemma Gf_zero (σ m L a : ℝ) : Gf σ m L a 0 = 0 := by simp [Gf]

lemma Gf_hasDerivAt (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    HasDerivAt (Gf σ m L a)
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
        Real.exp (-(1 / (2 * σ ^ 2 * L)) * (0 - -a - m * L) ^ 2) *
        Real.exp (-(2 * a * m / σ ^ 2)) * (2 * a / (σ ^ 2 * L)) / survival σ m L a) 0 := by
  have hq : HasDerivAt (fun y : ℝ => Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2))
      (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (0 - -a - m * L) ^ 2) *
        (-(1 / (2 * σ ^ 2 * L)) * (2 * (0 - -a - m * L)))) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => y - -a - m * L) 1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).sub_const (-a)).sub_const (m * L)
    have h2 := (h1.pow 2).const_mul (-(1 / (2 * σ ^ 2 * L)))
    have h3 := h2.exp
    refine h3.congr_deriv ?_
    simp
  have hf : HasDerivAt (fun y : ℝ => Real.exp (2 * a * y / (σ ^ 2 * L)) - 1)
      (Real.exp (2 * a * 0 / (σ ^ 2 * L)) * (2 * a / (σ ^ 2 * L))) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => 2 * a * y / (σ ^ 2 * L)) (2 * a / (σ ^ 2 * L)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (2 * a)).div_const (σ ^ 2 * L)
    exact (h1.exp).sub_const 1
  have h := ((hq.const_mul (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L))).mul_const
    (Real.exp (-(2 * a * m / σ ^ 2)))).mul hf |>.div_const (survival σ m L a)
  refine h.congr_deriv ?_
  simp


noncomputable def Ef (σ m h u : ℝ) : ℝ :=
  1 - (N (u + m * Real.sqrt h / σ) -
    Real.exp (-2 * u * (m * Real.sqrt h / σ)) * N (-u + m * Real.sqrt h / σ))

lemma surv_eq (σ m h u : ℝ) (hσ : 0 < σ) (hh : 0 < h) (hu : 0 < u) :
    1 - survival σ m h (σ * Real.sqrt h * u) = Ef σ m h u := by
  have hsq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hb : 0 < σ * Real.sqrt h * u := by positivity
  have hs : Real.sqrt (σ ^ 2 * h) = σ * Real.sqrt h := by
    rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hh2 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  unfold survival Ef
  rw [if_pos hb, hs]
  have e1 : (σ * Real.sqrt h * u + m * h) / (σ * Real.sqrt h) = u + m * Real.sqrt h / σ := by
    field_simp; linear_combination (-m) * hh2
  have e2 : (-(σ * Real.sqrt h * u) + m * h) / (σ * Real.sqrt h) = -u + m * Real.sqrt h / σ := by
    field_simp; linear_combination (-m) * hh2
  have e3 : -(2 * (σ * Real.sqrt h * u) * m / σ ^ 2) = -2 * u * (m * Real.sqrt h / σ) := by
    field_simp
  rw [e1, e2, e3]

lemma hq_eq (σ m L a h : ℝ) (hP : Standing σ L) (ha : 0 < a) (hh : 0 < h) :
    hazardQuotient σ m L a h = σ ^ 2 * ∫ u in Ioi (0:ℝ),
      Ef σ m h u * (Gf σ m L a (σ * Real.sqrt h * u) / (σ * Real.sqrt h)) := by
  obtain ⟨hσ, hL⟩ := hP
  have hsq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hb : 0 < σ * Real.sqrt h := by positivity
  have hh2 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  unfold hazardQuotient
  have h1 : ∫ y in Ioi (0:ℝ), (1 - survival σ m h y) * condDensity σ m L a y =
      ∫ y in Ioi (0:ℝ), (1 - survival σ m h y) * Gf σ m L a y :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => by
      rw [cond_eq_G σ m L a y ⟨hσ, hL⟩ ha (le_of_lt hy)])
  have h2 := integral_comp_mul_left_Ioi' (fun y => (1 - survival σ m h y) * Gf σ m L a y) 0 hb
  rw [mul_zero] at h2
  have h3 : ∫ x in Ioi (0:ℝ), (1 - survival σ m h (σ * Real.sqrt h * x)) *
      Gf σ m L a (σ * Real.sqrt h * x) =
      ∫ x in Ioi (0:ℝ), Ef σ m h x * Gf σ m L a (σ * Real.sqrt h * x) :=
    setIntegral_congr_fun measurableSet_Ioi (fun u hu => by
      rw [surv_eq σ m h u hσ hh hu])
  rw [h3] at h2
  rw [h1, ← h2]
  have h4 : ∫ u in Ioi (0:ℝ), Ef σ m h u * (Gf σ m L a (σ * Real.sqrt h * u) / (σ * Real.sqrt h)) =
      (∫ u in Ioi (0:ℝ), Ef σ m h u * Gf σ m L a (σ * Real.sqrt h * u)) / (σ * Real.sqrt h) := by
    rw [← integral_div]
    congr 1; ext u; ring
  rw [h4, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hh.le]

lemma delta_tendsto (σ m : ℝ) :
    Tendsto (fun h : ℝ => m * Real.sqrt h / σ) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous (fun h : ℝ => m * Real.sqrt h / σ) := by fun_prop
  have h2 := this.tendsto 0
  simp at h2
  exact h2.mono_left nhdsWithin_le_nhds

lemma Ef_tendsto (σ m u : ℝ) :
    Tendsto (fun h => Ef σ m h u) (𝓝[>] 0) (𝓝 (1 - (N u - N (-u)))) := by
  have hd := delta_tendsto σ m
  have hN := N_continuous
  have t1 : Tendsto (fun h : ℝ => N (u + m * Real.sqrt h / σ)) (𝓝[>] 0) (𝓝 (N u)) := by
    have h0 : Tendsto (fun h : ℝ => u + m * Real.sqrt h / σ) (𝓝[>] 0) (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).add hd
    exact (hN.tendsto u).comp h0
  have t2 : Tendsto (fun h : ℝ => N (-u + m * Real.sqrt h / σ)) (𝓝[>] 0) (𝓝 (N (-u))) := by
    have h0 : Tendsto (fun h : ℝ => -u + m * Real.sqrt h / σ) (𝓝[>] 0) (𝓝 (-u)) := by
      simpa using (tendsto_const_nhds (x := -u)).add hd
    exact (hN.tendsto (-u)).comp h0
  have t3 : Tendsto (fun h : ℝ => Real.exp (-2 * u * (m * Real.sqrt h / σ))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun h : ℝ => -2 * u * (m * Real.sqrt h / σ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hd.const_mul (-2 * u)
    have := (Real.continuous_exp.tendsto 0).comp h0
    rwa [Real.exp_zero] at this
  have := (tendsto_const_nhds (x := (1:ℝ))).sub (t1.sub (t3.mul t2))
  rw [one_mul] at this
  exact this

lemma G_slope (σ m L a u : ℝ) (hP : Standing σ L) (ha : 0 < a) (hu : 0 < u) :
    Tendsto (fun h : ℝ => Gf σ m L a (σ * Real.sqrt h * u) / (σ * Real.sqrt h)) (𝓝[>] 0)
      (𝓝 ((1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
        Real.exp (-(1 / (2 * σ ^ 2 * L)) * (0 - -a - m * L) ^ 2) *
        Real.exp (-(2 * a * m / σ ^ 2)) * (2 * a / (σ ^ 2 * L)) / survival σ m L a) * u)) := by
  have hσ := hP.1
  have hD := (Gf_hasDerivAt σ m L a hP ha).tendsto_slope_zero
  have ht : Tendsto (fun h : ℝ => σ * Real.sqrt h * u) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Continuous (fun h : ℝ => σ * Real.sqrt h * u) := by fun_prop
      have h2 := this.tendsto 0
      simp at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
      exact (by positivity : 0 < σ * Real.sqrt h * u).ne'
  have := (hD.comp ht).const_mul u
  refine (this.congr' ?_).trans_eq (by ring)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  simp only [Function.comp, zero_add, Gf_zero, sub_zero, smul_eq_mul]
  field_simp


noncomputable def Dc (σ m L a : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
    Real.exp (-(1 / (2 * σ ^ 2 * L)) * (0 - -a - m * L) ^ 2) *
    Real.exp (-(2 * a * m / σ ^ 2)) * (2 * a / (σ ^ 2 * L)) / survival σ m L a

lemma Ef_eq (σ m h u : ℝ) :
    Ef σ m h u = N (-(u + m * Real.sqrt h / σ)) +
      Real.exp (-2 * u * (m * Real.sqrt h / σ)) * N (m * Real.sqrt h / σ - u) := by
  unfold Ef
  have := N_add_neg (u + m * Real.sqrt h / σ)
  rw [show -u + m * Real.sqrt h / σ = m * Real.sqrt h / σ - u by ring]
  linarith

lemma hazard_lim (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    Tendsto (hazardQuotient σ m L a) (𝓝[>] 0) (𝓝 (σ ^ 2 / 2 * Dc σ m L a)) := by
  have hσ := hP.1
  obtain ⟨Cg, hCg⟩ := Gf_le σ m L a hP ha
  set M := |m| / σ with hM
  set C := ((1 + Real.exp (16 * M ^ 2)) + (1 + Real.exp (4 * M ^ 2)) * Real.exp (M ^ 2 / 4)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hmain : Tendsto (fun h : ℝ => ∫ u in Ioi (0:ℝ),
      Ef σ m h u * (Gf σ m L a (σ * Real.sqrt h * u) / (σ * Real.sqrt h))) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0:ℝ), (1 - (N u - N (-u))) * (Dc σ m L a * u))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => C * Cg * (u * Real.exp (-(1 / 16) * u ^ 2))) ?_ ?_ ?_ ?_
    · filter_upwards with h
      have hN := N_continuous
      refine Continuous.aestronglyMeasurable ?_
      have hG : Continuous (Gf σ m L a) := by unfold Gf; fun_prop
      unfold Ef
      fun_prop
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      have hsq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh.1
      have hsq1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.2 hh.2.le
      have hb : 0 < σ * Real.sqrt h := by positivity
      have hδ : |m * Real.sqrt h / σ| ≤ M := by
        rw [hM, abs_div, abs_mul, abs_of_pos hsq, abs_of_pos hσ]
        apply div_le_div_of_nonneg_right _ hσ.le
        nlinarith [abs_nonneg m]
      have hE1 := Ebound M (m * Real.sqrt h / σ) u hδ hu'.le
      rw [← Ef_eq] at hE1
      have hE0 : 0 ≤ Ef σ m h u := by
        rw [Ef_eq]; have := N_nonneg (-(u + m * Real.sqrt h / σ)); have := N_nonneg (m * Real.sqrt h / σ - u)
        positivity
      have hG0 := Gf_nonneg σ m L a (σ * Real.sqrt h * u) hP ha (by positivity)
      have hG1 := hCg (σ * Real.sqrt h * u) (by positivity)
      have hG2 : Gf σ m L a (σ * Real.sqrt h * u) / (σ * Real.sqrt h) ≤ Cg * u := by
        rw [div_le_iff₀ hb]; nlinarith
      have hG3 : 0 ≤ Gf σ m L a (σ * Real.sqrt h * u) / (σ * Real.sqrt h) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hE0 hG3)]
      calc Ef σ m h u * (Gf σ m L a (σ * Real.sqrt h * u) / (σ * Real.sqrt h))
          ≤ (C * Real.exp (-(1 / 16) * u ^ 2)) * (Cg * u) :=
            mul_le_mul hE1 hG2 hG3 (by positivity)
        _ = _ := by ring
    · exact ((integrable_mul_exp_neg_mul_sq (b := 1 / 16) (by norm_num)).const_mul (C * Cg)).integrableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (Ef_tendsto σ m u).mul (G_slope σ m L a u hP ha hu)
  have hint : ∫ u in Ioi (0:ℝ), (1 - (N u - N (-u))) * (Dc σ m L a * u) = Dc σ m L a / 2 := by
    have : ∀ u : ℝ, (1 - (N u - N (-u))) * (Dc σ m L a * u) = (2 * Dc σ m L a) * (u * N (-u)) := by
      intro u
      have := N_add_neg u
      have e : 1 - (N u - N (-u)) = 2 * N (-u) := by linarith
      rw [e]; ring
    simp_rw [this]
    rw [integral_const_mul, uN_integral]; ring
  rw [hint] at hmain
  have := hmain.const_mul (σ ^ 2)
  refine (this.congr' ?_).trans_eq (by ring)
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hq_eq σ m L a h hP ha hh).symm


lemma Lambda_eq (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    σ ^ 2 / 2 * Dc σ m L a =
      a / Real.sqrt (2 * Real.pi * σ ^ 2 * L ^ 3) *
      (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (a + m * L) ^ 2) /
        (N ((a + m * L) / Real.sqrt (σ ^ 2 * L)) -
          Real.exp (-(2 * a * m / σ ^ 2)) *
            N ((-a + m * L) / Real.sqrt (σ ^ 2 * L)))) := by
  obtain ⟨hσ, hL⟩ := hP
  have hS : N ((a + m * L) / Real.sqrt (σ ^ 2 * L)) -
          Real.exp (-(2 * a * m / σ ^ 2)) * N ((-a + m * L) / Real.sqrt (σ ^ 2 * L))
        = survival σ m L a := by
    unfold survival; rw [if_pos ha]
  rw [hS]
  have hpos := S0_pos σ m L a ⟨hσ, hL⟩ ha
  have hs : 0 < Real.sqrt (2 * Real.pi * σ ^ 2 * L) := Real.sqrt_pos.2 (by positivity)
  have hs3 : Real.sqrt (2 * Real.pi * σ ^ 2 * L ^ 3) = Real.sqrt (2 * Real.pi * σ ^ 2 * L) * L := by
    rw [show 2 * Real.pi * σ ^ 2 * L ^ 3 = (2 * Real.pi * σ ^ 2 * L) * L ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
  have hexp : Real.exp (-(1 / (2 * σ ^ 2 * L)) * (0 - -a - m * L) ^ 2) *
      Real.exp (-(2 * a * m / σ ^ 2)) = Real.exp (-(1 / (2 * σ ^ 2 * L)) * (a + m * L) ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  unfold Dc
  rw [hs3]
  have : 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
      Real.exp (-(1 / (2 * σ ^ 2 * L)) * (0 - -a - m * L) ^ 2) *
      Real.exp (-(2 * a * m / σ ^ 2)) = 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
      (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (0 - -a - m * L) ^ 2) *
      Real.exp (-(2 * a * m / σ ^ 2))) := by ring
  rw [this, hexp]
  field_simp

theorem d25_aux (σ m L a : ℝ)
    (hP : Standing σ L) (ha : 0 < a) :
    ∃ D : ℝ, HasDerivWithinAt (condDensity σ m L a) D (Set.Ici 0) 0 ∧
      Tendsto (hazardQuotient σ m L a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2 / 2 * D)) := by
  refine ⟨Dc σ m L a, ?_, hazard_lim σ m L a hP ha⟩
  have := (Gf_hasDerivAt σ m L a hP ha).hasDerivWithinAt (s := Set.Ici 0)
  exact this.congr (fun y hy => cond_eq_G σ m L a y hP ha hy) (cond_eq_G σ m L a 0 hP ha le_rfl)

theorem corollary_aux (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    let Λ := a / Real.sqrt (2 * Real.pi * σ ^ 2 * L ^ 3) *
      (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (a + m * L) ^ 2) /
        (N ((a + m * L) / Real.sqrt (σ ^ 2 * L)) -
          Real.exp (-(2 * a * m / σ ^ 2)) *
            N ((-a + m * L) / Real.sqrt (σ ^ 2 * L))))
    Tendsto (hazardQuotient σ m L a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Λ) ∧
    HasDerivWithinAt (condDensity σ m L a) (2 / σ ^ 2 * Λ) (Set.Ici 0) 0 := by
  intro Λ
  have hΛ : Λ = σ ^ 2 / 2 * Dc σ m L a := (Lambda_eq σ m L a hP ha).symm
  have hσ := hP.1
  refine ⟨hΛ ▸ hazard_lim σ m L a hP ha, ?_⟩
  have h2 : 2 / σ ^ 2 * Λ = Dc σ m L a := by rw [hΛ]; field_simp
  rw [h2]
  obtain ⟨D, hD, _⟩ := d25_aux σ m L a hP ha
  have := (Gf_hasDerivAt σ m L a hP ha).hasDerivWithinAt (s := Set.Ici 0)
  exact this.congr (fun y hy => cond_eq_G σ m L a y hP ha hy) (cond_eq_G σ m L a 0 hP ha le_rfl)

end IncInfoDebt.FallenAngel

open IncInfoDebt.FallenAngel Filter

theorem solution (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    let Λ := a / Real.sqrt (2 * Real.pi * σ ^ 2 * L ^ 3) *
      (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (a + m * L) ^ 2) /
        (N ((a + m * L) / Real.sqrt (σ ^ 2 * L)) -
          Real.exp (-(2 * a * m / σ ^ 2)) *
            N ((-a + m * L) / Real.sqrt (σ ^ 2 * L))))
    Tendsto (hazardQuotient σ m L a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Λ) ∧
    HasDerivWithinAt (condDensity σ m L a) (2 / σ ^ 2 * Λ) (Set.Ici 0) 0 :=
  corollary_aux σ m L a hP ha
