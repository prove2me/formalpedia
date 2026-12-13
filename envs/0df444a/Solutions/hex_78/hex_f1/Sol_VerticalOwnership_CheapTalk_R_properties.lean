-- Prove2me | solution 1 for VerticalOwnership.CheapTalk.R_properties
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T23:31:42.083069+00:00
-- url     : https://prove2.me/submissions/6b1890e2-ea61-434b-a039-28d19083ad61

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting

open MeasureTheory ProbabilityTheory Filter Topology
open VerticalOwnership.CheapTalk

set_option autoImplicit false

lemma vo_cont (P : Measure ℝ) [IsProbabilityMeasure P] (h : P ≪ volume) : Continuous (cdf P) := by
  have hm : Monotone (cdf P) := monotone_cdf P
  have hL : ∀ x, Function.leftLim (cdf P) x = cdf P x := by
    intro x
    have h1 := (cdf P).measure_singleton x
    rw [measure_cdf] at h1
    have h0 : P {x} = 0 := h (by simp)
    rw [h0] at h1
    have h2 : cdf P x - Function.leftLim (cdf P) x ≤ 0 := by
      have := ENNReal.ofReal_eq_zero.mp h1.symm
      exact this
    have h3 : Function.leftLim (cdf P) x ≤ cdf P x := hm.leftLim_le le_rfl
    linarith
  rw [continuous_iff_continuousAt]
  intro x
  rw [hm.continuousAt_iff_leftLim_eq_rightLim]
  rw [hL x]
  have h1 := hm.tendsto_rightLim x
  have h2 : Tendsto (cdf P) (𝓝[>] x) (𝓝 (cdf P x)) :=
    ((cdf P).right_continuous x).tendsto.mono_left (nhdsWithin_mono _ (fun y hy => Set.mem_Ici.mpr (le_of_lt hy)))
  exact (tendsto_nhds_unique h1 h2).symm

lemma vo_zs (M : Model) (hM : M.Standing) : 0 < M.zs ∧ M.zs < 1 := by
  have h1 := hM.c_pos
  have h2 := hM.c_lt_w
  unfold Model.zs
  have hw : 0 < M.w := by linarith
  constructor
  · have : M.c / M.w < 1 := (div_lt_one hw).mpr h2
    linarith
  · have : 0 < M.c / M.w := div_pos h1 hw
    linarith

lemma vo_a (M : Model) (hM : M.Standing) :
    cdf M.P (M.Finv M.zs) = M.zs ∧ M.εlo ≤ M.Finv M.zs := by
  haveI := hM.prob
  have hc := vo_cont M.P hM.density
  obtain ⟨hz0, hz1⟩ := vo_zs M hM
  have hS : {x : ℝ | M.zs ≤ cdf M.P x}.Nonempty := by
    have := (tendsto_cdf_atTop M.P).eventually (lt_mem_nhds hz1)
    obtain ⟨x, hx⟩ := this.exists
    exact ⟨x, hx.le⟩
  have hB : BddBelow {x : ℝ | M.zs ≤ cdf M.P x} := by
    have := (tendsto_cdf_atBot M.P).eventually (gt_mem_nhds hz0)
    obtain ⟨b, hb⟩ := eventually_atBot.mp this
    refine ⟨b, fun x hx => ?_⟩
    by_contra hlt
    push_neg at hlt
    have := hb x hlt.le
    have := hx
    simp only [Set.mem_setOf_eq] at this
    linarith [hb x hlt.le]
  have hclosed : IsClosed {x : ℝ | M.zs ≤ cdf M.P x} := isClosed_le continuous_const hc
  have hmem : M.Finv M.zs ∈ {x : ℝ | M.zs ≤ cdf M.P x} := hclosed.csInf_mem hS hB
  have hle : cdf M.P (M.Finv M.zs) ≤ M.zs := by
    by_contra hgt
    push_neg at hgt
    -- continuity: nearby smaller points still satisfy
    have hev : ∀ᶠ x in 𝓝 (M.Finv M.zs), M.zs < cdf M.P x :=
      hc.continuousAt.eventually (lt_mem_nhds hgt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hm2 : M.Finv M.zs - ε / 2 ∈ {x : ℝ | M.zs ≤ cdf M.P x} := by
      have := hball (y := M.Finv M.zs - ε / 2) (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
      exact this.le
    have h3 : M.Finv M.zs ≤ M.Finv M.zs - ε / 2 := csInf_le hB hm2
    linarith
  have heq : cdf M.P (M.Finv M.zs) = M.zs := le_antisymm hle hmem
  refine ⟨heq, ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 := monotone_cdf M.P hlt.le
  rw [hM.cdf_εlo, heq] at h1
  linarith

lemma vo_main (M : Model) (hM : M.Standing) :
    StrictMonoOn M.R (Set.Ioi 0) ∧
    Tendsto M.R (𝓝[>] 0) (𝓝 M.zs) ∧
    Tendsto M.R atTop (𝓝 1) ∧
    ∀ d : ℝ, 0 < d → M.zs < M.R d ∧ M.R d < 1 := by
  haveI := hM.prob
  have hc := vo_cont M.P hM.density
  obtain ⟨hz0, hz1⟩ := vo_zs M hM
  obtain ⟨ha, hae⟩ := vo_a M hM
  set a := M.Finv M.zs with ha_def
  set F := cdf M.P with hF
  have hmono : Monotone F := monotone_cdf M.P
  have hle1 : ∀ x, F x ≤ 1 := cdf_le_one M.P
  have hge0 : ∀ x, 0 ≤ F x := cdf_nonneg M.P
  have hsm : ∀ x y, a ≤ x → x < y → F x < 1 → F x < F y := fun x y h1 h2 h3 =>
    hM.strictMono x y (le_trans hae h1) h2 h3
  have hint : ∀ u v : ℝ, IntervalIntegrable F volume u v := fun u v => hc.intervalIntegrable u v
  have hR : ∀ d, M.R d = (1 / d) * ∫ x in a..d + a, F x := fun d => rfl
  -- bounds on integrals
  have hlow : ∀ d, 0 < d → M.zs * d ≤ ∫ x in a..a + d, F x := by
    intro d hd
    have := intervalIntegral.integral_mono_on (by linarith : a ≤ a + d) (intervalIntegrable_const (c := M.zs)) (hint a (a+d))
      (fun x hx => by rw [← ha]; exact hmono hx.1)
    simpa [mul_comm] using this
  have hup : ∀ d, 0 < d → ∫ x in a..a + d, F x ≤ F (a + d) * d := by
    intro d hd
    have := intervalIntegral.integral_mono_on (by linarith : a ≤ a + d) (hint a (a+d)) (intervalIntegrable_const (c := F (a+d)))
      (fun x hx => hmono hx.2)
    simpa [mul_comm] using this
  have hFa : ∀ d, 0 < d → M.zs < F (a + d) := by
    intro d hd
    rw [← ha]; exact hsm a (a + d) le_rfl (by linarith) (by rw [ha]; exact hz1)
  have hgt : ∀ d, 0 < d → M.zs * d < ∫ x in a..a + d, F x := by
    intro d hd
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ => M.zs) (g := F)
      (a := a) (b := a + d) (by linarith) continuousOn_const hc.continuousOn
      (fun x hx => by rw [← ha]; exact hmono hx.1.le) ⟨a + d, ⟨by linarith, le_rfl⟩, hFa d hd⟩
    simpa [mul_comm] using this
  have hlt1 : ∀ d, 0 < d → ∫ x in a..a + d, F x < d := by
    intro d hd
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := F) (g := fun _ => (1:ℝ))
      (a := a) (b := a + d) (by linarith) hc.continuousOn continuousOn_const
      (fun x hx => hle1 x) ⟨a, ⟨le_rfl, by linarith⟩, by rw [ha]; exact hz1⟩
    simpa using this
  have hR' : ∀ d, 0 < d → M.R d = (∫ x in a..a + d, F x) / d := by
    intro d hd
    rw [hR, add_comm d a]; ring
  have hbd : ∀ d : ℝ, 0 < d → M.zs < M.R d ∧ M.R d < 1 := by
    intro d hd
    rw [hR' d hd]
    constructor
    · rw [lt_div_iff₀ hd]; exact hgt d hd
    · rw [div_lt_one hd]; exact hlt1 d hd
  have hRle : ∀ d, 0 < d → M.R d ≤ F (a + d) := by
    intro d hd
    rw [hR' d hd, div_le_iff₀ hd]; exact hup d hd
  refine ⟨?_, ?_, ?_, hbd⟩
  · intro d1 hd1 d2 hd2 h12
    have hd1 : 0 < d1 := hd1
    have hd2 : 0 < d2 := hd2
    rw [hR' d1 hd1, hR' d2 hd2, div_lt_div_iff₀ hd1 hd2]
    have hsplit : ∫ x in a..a + d2, F x = (∫ x in a..a + d1, F x) + ∫ x in a + d1..a + d2, F x :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    set J := ∫ x in a + d1..a + d2, F x with hJ
    have hJge : F (a + d1) * (d2 - d1) ≤ J := by
      have := intervalIntegral.integral_mono_on (by linarith : a + d1 ≤ a + d2)
        (intervalIntegrable_const (c := F (a + d1))) (hint _ _) (fun x hx => hmono hx.1)
      simpa [mul_comm] using this
    have hI1 := hup d1 hd1
    rw [hsplit]
    rcases (hle1 (a + d1)).lt_or_eq with hlt | heq
    · have hJlt : F (a + d1) * (d2 - d1) < J := by
        have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ => F (a + d1)) (g := F)
          (a := a + d1) (b := a + d2) (by linarith) continuousOn_const hc.continuousOn
          (fun x hx => hmono hx.1.le) ⟨a + d2, ⟨by linarith, le_rfl⟩, hsm (a + d1) (a + d2) (by linarith) (by linarith) hlt⟩
        simpa [mul_comm] using this
      have e1 : F (a + d1) * (d2 - d1) * d1 < J * d1 := mul_lt_mul_of_pos_right hJlt hd1
      have e2 : (∫ x in a..a + d1, F x) * (d2 - d1) ≤ F (a + d1) * d1 * (d2 - d1) :=
        mul_le_mul_of_nonneg_right hI1 (by linarith)
      nlinarith
    · have hI2 := hlt1 d1 hd1
      rw [heq] at hJge
      have e2 : (∫ x in a..a + d1, F x) * (d2 - d1) < d1 * (d2 - d1) :=
        mul_lt_mul_of_pos_right hI2 (by linarith)
      have e1 : (d2 - d1) * d1 ≤ J * d1 := mul_le_mul_of_nonneg_right (by linarith) hd1.le
      nlinarith
  · have hcont : Tendsto (fun d : ℝ => F (a + d)) (𝓝[>] 0) (𝓝 M.zs) := by
      have h0 : Tendsto (fun d : ℝ => F (a + d)) (𝓝 0) (𝓝 (F (a + 0))) :=
        (hc.comp (continuous_const.add continuous_id)).tendsto 0
      rw [add_zero, ha] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcont ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with d hd using (hbd d hd).1.le
    · filter_upwards [self_mem_nhdsWithin] with d hd using hRle d hd
  · rw [tendsto_order]
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    swap
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd using lt_trans (hbd d hd).2 hc
    by_cases hc0 : c ≤ 0
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd using lt_of_le_of_lt hc0 (lt_trans hz0 (hbd d hd).1)
    push_neg at hc0
    set c' := (c + 1) / 2 with hc'
    have hcc : c < c' := by rw [hc']; linarith
    have hc1 : c' < 1 := by rw [hc']; linarith
    obtain ⟨x0, hx0⟩ := eventually_atTop.mp ((tendsto_cdf_atTop M.P).eventually (lt_mem_nhds hc1))
    set T := max (x0 - a) 1 with hT
    have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hFT : c' < F (a + T) := hx0 _ (by have := le_max_left (x0 - a) 1; linarith)
    filter_upwards [eventually_gt_atTop (max T (c' * T / (c' - c)))] with d hd
    have hdT : T < d := lt_of_le_of_lt (le_max_left _ _) hd
    have hd0 : 0 < d := lt_trans hT0 hdT
    have hd2 : c' * T / (c' - c) < d := lt_of_le_of_lt (le_max_right _ _) hd
    rw [div_lt_iff₀ (by linarith)] at hd2
    have hsp : ∫ x in a..a + d, F x = (∫ x in a..a + T, F x) + ∫ x in a + T..a + d, F x :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    have h1 : 0 ≤ ∫ x in a..a + T, F x := le_trans (by positivity) (hlow T hT0)
    have h2 : F (a + T) * (d - T) ≤ ∫ x in a + T..a + d, F x := by
      have := intervalIntegral.integral_mono_on (by linarith : a + T ≤ a + d)
        (intervalIntegrable_const (c := F (a + T))) (hint _ _) (fun x hx => hmono hx.1)
      simpa [mul_comm] using this
    rw [hR' d hd0, lt_div_iff₀ hd0, hsp]
    nlinarith

theorem solution (M : Model) (hM : M.Standing) :
    StrictMonoOn M.R (Set.Ioi 0) ∧
    Tendsto M.R (𝓝[>] 0) (𝓝 M.zs) ∧
    Tendsto M.R atTop (𝓝 1) ∧
    ∀ d : ℝ, 0 < d → M.zs < M.R d ∧ M.R d < 1 := vo_main M hM
