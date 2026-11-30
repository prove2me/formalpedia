-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_inverse_scale_plugin_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:44.68856+00:00
-- url     : https://prove2.me/submissions/72334007-4970-4baa-a58d-0bc4cd805814

import Mathlib

theorem solution (p : ℝ → ℝ) (hp : ∀ δ, p δ ≤ 1) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    0 < sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R} ∧
    sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R} ≤ 1 ∧
    ∀ η > 0, ∃ δ ∈ Set.Ioc (0 : ℝ) 1,
      p δ + (8 / δ * R + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)) ≤
        9 * R / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R} +
          Real.sqrt (Real.log (Real.logb 2 (2 / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R})) / n)
            + η := by
  set S := {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R} with hSdef
  set m := min R 1 with hm
  have hm0 : 0 < m := lt_min hR one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmR : m ≤ R := min_le_left _ _
  have hmS : m ∈ S := ⟨⟨hm0, hm1⟩, by nlinarith [hp m]⟩
  have hne : S.Nonempty := ⟨m, hmS⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.1.2⟩
  have hpos : 0 < sSup S := lt_of_lt_of_le hm0 (le_csSup hbdd hmS)
  have hle1 : sSup S ≤ 1 := csSup_le hne (fun x hx => hx.1.2)
  refine ⟨hpos, hle1, fun η hη => ?_⟩
  set s := sSup S
  let q : ℝ → ℝ := fun δ => 9 * R / δ + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)
  have hlogb : 1 ≤ Real.logb 2 (2 / s) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    rw [le_div_iff₀ hpos]; nlinarith
  have hq : ContinuousAt q s := by
    have h1 : ContinuousAt (fun δ : ℝ => 9 * R / δ) s :=
      continuousAt_const.div continuousAt_id hpos.ne'
    have h2 : ContinuousAt (fun δ : ℝ => Real.logb 2 (2 / δ)) s := by
      have : ContinuousAt (fun δ : ℝ => 2 / δ) s := continuousAt_const.div continuousAt_id hpos.ne'
      exact this.logb (by positivity)
    have h3 : ContinuousAt (fun δ : ℝ => Real.log (Real.logb 2 (2 / δ))) s :=
      h2.log (by linarith)
    exact h1.add (Real.continuous_sqrt.continuousAt.comp (h3.div_const _))
  obtain ⟨ρ, hρ, hρq⟩ := Metric.continuousAt_iff.1 hq η hη
  obtain ⟨d, hdS, hdlt⟩ := exists_lt_of_lt_csSup hne (show s - ρ < s by linarith)
  have hds : d ≤ s := le_csSup hbdd hdS
  have hd0 : 0 < d := hdS.1.1
  refine ⟨d, hdS.1, ?_⟩
  have hdist : dist d s < ρ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hqd := hρq hdist
  rw [Real.dist_eq, abs_lt] at hqd
  have hpd : p d ≤ R / d := by rw [le_div_iff₀ hd0]; linarith [hdS.2]
  have e : R / d + (8 / d * R + Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n)) = q d := by
    simp only [q]; field_simp; ring
  have : q d < q s + η := by linarith [hqd.2]
  simp only [q] at this
  linarith
