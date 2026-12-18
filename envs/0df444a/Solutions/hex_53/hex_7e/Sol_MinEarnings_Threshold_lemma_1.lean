-- Prove2me | solution 1 for MinEarnings.Threshold.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:18:12.694272+00:00
-- url     : https://prove2.me/submissions/1f628267-ad4c-440a-9120-b6d55bc4ad1e

import Mathlib
import Definitions.hex_8b.hex_1b.Def_MinEarnings_Threshold_Setting

open MinEarnings.Threshold

theorem solution (D S : ℝ → ℝ) (pStar wStar : ℝ)
    (hA : Assumptions D S pStar wStar) :
    (∃ H : ℝ → ℝ, IsCostInverse S H) ∧
      ∀ H : ℝ → ℝ, IsCostInverse S H →
        StrictMonoOn H (Set.Ioi 0) ∧
        (∀ x, 0 < x → DifferentiableAt ℝ H x) ∧
        StrictAntiOn (fun x => H x / x) (Set.Ioi 0) := by
  have Spos := hA.S_pos
  have Smono := hA.S_strictMonoOn
  -- the cost is strictly increasing on [0, ∞)
  have Cmono : StrictMonoOn (cost S) (Set.Ici 0) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) ≤ a := ha
    have hb' : 0 < b := lt_of_le_of_lt ha' hab
    have h1 : S a < S b := Smono ha hb hab
    have h2 := Spos b hb'
    unfold cost
    nlinarith
  have Ccont : ContinuousOn (cost S) (Set.Ici 0) := by
    unfold cost
    exact continuousOn_id.mul hA.S_continuousOn
  have C0 : cost S 0 = 0 := by simp [cost]
  have Cpos : ∀ z, 0 < z → 0 < cost S z := fun z hz => mul_pos hz (Spos z hz)
  refine ⟨?_, ?_⟩
  · -- existence by the intermediate value theorem
    have ex : ∀ x, 0 < x → ∃ z, 0 < z ∧ cost S z = x := by
      intro x hx
      set z1 := max 1 (x / S 1)
      have hS1 := Spos 1 one_pos
      have hz1 : 1 ≤ z1 := le_max_left _ _
      have hz1' : x / S 1 ≤ z1 := le_max_right _ _
      have hSz1 : S 1 ≤ S z1 := by
        rcases eq_or_lt_of_le hz1 with h | h
        · rw [h]
        · exact (Smono (by simp) (by simp; linarith) h).le
      have hC1 : x ≤ cost S z1 := by
        unfold cost
        have : x ≤ z1 * S 1 := by rwa [div_le_iff₀ hS1] at hz1'
        nlinarith
      have hsub : Set.Icc 0 z1 ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
      obtain ⟨z, hz, hzx⟩ := intermediate_value_Icc (by linarith) (Ccont.mono hsub)
        ⟨by rw [C0]; exact hx.le, hC1⟩
      refine ⟨z, ?_, hzx⟩
      rcases eq_or_lt_of_le hz.1 with h | h
      · rw [← h, C0] at hzx; linarith
      · exact h
    choose! H hH using ex
    exact ⟨H, fun x hx => hH x hx⟩
  · intro H hH
    have Hinj : ∀ a b, 0 ≤ a → 0 ≤ b → cost S a = cost S b → a = b :=
      fun a b ha hb h => Cmono.injOn ha hb h
    have HC : ∀ z, 0 < z → H (cost S z) = z := by
      intro z hz
      obtain ⟨h1, h2⟩ := hH (cost S z) (Cpos z hz)
      exact Hinj _ _ h1.le hz.le h2
    have Hmono : StrictMonoOn H (Set.Ioi 0) := by
      intro x hx y hy hxy
      by_contra hle
      rw [not_lt] at hle
      have h1 := hH x hx
      have h2 := hH y hy
      have := Cmono.monotoneOn (show (0:ℝ) ≤ H y from h2.1.le) (show (0:ℝ) ≤ H x from h1.1.le) hle
      rw [h1.2, h2.2] at this
      linarith
    refine ⟨Hmono, ?_, ?_⟩
    · intro x hx
      obtain ⟨hHx, hCx⟩ := hH x hx
      have hcont : ContinuousAt H x := by
        apply continuousAt_of_monotoneOn_of_image_mem_nhds Hmono.monotoneOn (Ioi_mem_nhds hx)
        have : H '' Set.Ioi 0 = Set.Ioi 0 := by
          ext z
          constructor
          · rintro ⟨y, hy, rfl⟩; exact (hH y hy).1
          · intro hz; exact ⟨cost S z, Cpos z hz, HC z hz⟩
        rw [this]; exact Ioi_mem_nhds hHx
      have hSd := (hA.S_differentiableAt (H x) hHx).hasDerivAt
      have hCd : HasDerivAt (cost S) (1 * S (H x) + H x * deriv S (H x)) (H x) :=
        (hasDerivAt_id (H x)).mul hSd
      have hnn : 0 ≤ deriv S (H x) := by
        apply hSd.hasDerivWithinAt.nonneg_of_monotoneOn _ Smono.monotoneOn
        rw [accPt_iff_nhds]
        intro U hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
        refine ⟨H x + ε / 2, ⟨hball ?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq]
          rw [show H x + ε / 2 - H x = ε / 2 by ring, abs_of_pos (by linarith)]
          linarith
        · show (0:ℝ) ≤ H x + ε / 2; linarith
        · intro h; linarith
      have hne : 1 * S (H x) + H x * deriv S (H x) ≠ 0 := by
        have := Spos (H x) hHx
        have := mul_nonneg hHx.le hnn
        linarith
      have hfg : ∀ᶠ y in nhds x, cost S (H y) = y := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact (hH y hy).2
      exact (HasDerivAt.of_local_left_inverse hcont hCd hne hfg).differentiableAt
    · intro x hx y hy hxy
      have h1 := hH x hx
      have h2 := hH y hy
      have e : ∀ z, 0 < z → H z / z = 1 / S (H z) := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := hH z hz
        have := Spos (H z) hz1
        have hz3 : H z * S (H z) = z := hz2
        calc H z / z = H z / (H z * S (H z)) := by rw [hz3]
          _ = 1 / S (H z) := by field_simp
      simp only []
      rw [e x hx, e y hy]
      have hS := Smono (show (0:ℝ) ≤ H x from h1.1.le) (show (0:ℝ) ≤ H y from h2.1.le)
        (Hmono hx hy hxy)
      exact one_div_lt_one_div_of_lt (Spos _ h1.1) hS
