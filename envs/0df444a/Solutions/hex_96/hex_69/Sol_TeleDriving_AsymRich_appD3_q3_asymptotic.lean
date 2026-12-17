-- Prove2me | solution 1 for TeleDriving.AsymRich.appD3_q3_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:49:15.77862+00:00
-- url     : https://prove2.me/submissions/4358c702-dcfd-4139-a211-eb0d5e49bd51

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AsymRich

open Filter in
theorem main (s alpha : ℝ) (hs : 0 < s) (ha : 2 < alpha) (q3 : ℝ → ℝ)
    (hq3 : ∀ᶠ lam in Filter.atTop, lam * s ≤ q3 lam ∧ q3 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q3 lam) = 1) :
    Filter.Tendsto (fun lam : ℝ => lam * s / q3 lam) Filter.atTop (nhds 1) := by
  set c : ℝ := (alpha - 2) * s with hc
  have hcpos : 0 < c := mul_pos (by linarith) hs
  have hB : Tendsto (fun lam : ℝ => 1 / Real.sqrt (c * lam)) atTop (nhds 0) := by
    have h1 : Tendsto (fun lam : ℝ => Real.sqrt (c * lam)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hcpos)
    have := h1.inv_tendsto_atTop
    refine this.congr (fun x => ?_)
    simp
  have hlow : Tendsto (fun lam : ℝ => 1 - 1 / Real.sqrt (c * lam)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hq3, eventually_gt_atTop (0:ℝ), eventually_gt_atTop (1 / c)] with lam h hl hl2
    obtain ⟨h1, h2, h3⟩ := h
    set m := TeleDriving.ScarceFleet.mLam alpha s lam with hm
    have hmf : alpha * lam * s - 1 ≤ (m : ℝ) := by
      have := Nat.lt_floor_add_one (alpha * lam * s)
      simp only [hm, TeleDriving.ScarceFleet.mLam]; linarith
    have hq0 : 0 < q3 lam := lt_of_lt_of_le (mul_pos hl hs) h1
    set w := Real.sqrt ((m : ℝ) - q3 lam + 1) with hw
    unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes at h3
    have hwpos : 0 < w := by
      apply Real.sqrt_pos.2
      linarith
    have hden : 0 < s / w + s := by positivity
    have hq : q3 lam = lam * (s / w + s) := by
      rw [← hw] at h3
      have hne : q3 lam * (1 / (s / w + s)) ≠ 0 := by
        intro h0; rw [h0] at h3; simp at h3
      rw [div_eq_one_iff_eq hne] at h3
      field_simp at h3 ⊢
      linarith
    have hqle : q3 lam ≤ 2 * (lam * s) := by
      rw [hq]
      have : s / w ≤ s := by
        have : 1 ≤ w := by
          rw [hw]; apply Real.one_le_sqrt.2; linarith
        rw [div_le_iff₀ hwpos]; nlinarith
      nlinarith
    have hwsq : c * lam ≤ w ^ 2 := by
      rw [hw, Real.sq_sqrt (by linarith)]
      rw [hc]; nlinarith
    have hsq : Real.sqrt (c * lam) ≤ w := Real.sqrt_le_iff.2 ⟨hwpos.le, hwsq⟩
    have hsqpos : 0 < Real.sqrt (c * lam) := Real.sqrt_pos.2 (mul_pos hcpos hl)
    have ht : 1 / w ≤ 1 / Real.sqrt (c * lam) := one_div_le_one_div_of_le hsqpos hsq
    have hr : lam * s / q3 lam = 1 / (1 / w + 1) := by
      rw [hq]; field_simp
    rw [hr]
    have hp : 0 < 1 / w := by positivity
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_pos hp hp]
  · filter_upwards [hq3, eventually_gt_atTop (0:ℝ)] with lam h hl
    obtain ⟨h1, -, -⟩ := h
    have hq0 : 0 < q3 lam := lt_of_lt_of_le (mul_pos hl hs) h1
    exact (div_le_one hq0).2 h1
end TeleDriving.AsymRich

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha : 2 < alpha) (q3 : ℝ → ℝ)
    (hq3 : ∀ᶠ lam in Filter.atTop, lam * s ≤ q3 lam ∧ q3 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q3 lam) = 1) :
    Filter.Tendsto (fun lam : ℝ => lam * s / q3 lam) Filter.atTop (nhds 1) :=
  TeleDriving.AsymRich.main s alpha hs ha q3 hq3
