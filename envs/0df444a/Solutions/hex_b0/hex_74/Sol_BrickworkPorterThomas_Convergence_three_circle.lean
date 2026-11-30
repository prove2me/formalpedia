-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.three_circle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:12:11.872325+00:00
-- url     : https://prove2.me/submissions/7051a326-c6ca-4a3c-8a1a-e3da16393960

import Mathlib
import Definitions.hex_a3.hex_d2.Def_BrickworkPorterThomas_Convergence_Densities
open BrickworkPorterThomas.Convergence Complex Complex.HadamardThreeLines
namespace BPTThreeCircle
lemma key (H : ℂ → ℂ) (r₁ r₂ : ℝ) (h₁ : 0 < r₁)
    (hH : AnalyticOnNhd ℂ H {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (a r b : ℝ) (ha1 : r₁ ≤ a) (hab : a < b) (hb2 : b ≤ r₂) (har : a ≤ r) (hrb : r ≤ b) :
    circleMax H r ≤
      circleMax H a ^ (Real.log (b / r) / Real.log (b / a)) *
        circleMax H b ^ (1 - Real.log (b / r) / Real.log (b / a)) := by
  set A : Set ℂ := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} with hA
  have ha0 : 0 < a := lt_of_lt_of_le h₁ ha1
  have hr0 : 0 < r := lt_of_lt_of_le ha0 har
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab.le
  have hcont : ContinuousOn H A := hH.continuousOn
  have hAc : IsCompact A := by
    refine (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz; simpa using hz.2
  obtain ⟨K, hK⟩ := hAc.exists_bound_of_continuousOn hcont
  have hsph : ∀ s, r₁ ≤ s → s ≤ r₂ → Metric.sphere (0 : ℂ) s ⊆ A := by
    intro s h1 h2 z hz
    have : ‖z‖ = s := by simpa using hz
    exact ⟨this ▸ h1, this ▸ h2⟩
  have hbdd : ∀ s, r₁ ≤ s → s ≤ r₂ → BddAbove ((fun z => ‖H z‖) '' Metric.sphere (0 : ℂ) s) := by
    intro s h1 h2
    refine ⟨K, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hK z (hsph s h1 h2 hz)
  have hle : ∀ s, r₁ ≤ s → s ≤ r₂ → ∀ z : ℂ, ‖z‖ = s → ‖H z‖ ≤ circleMax H s := by
    intro s h1 h2 z hz
    exact le_csSup (hbdd s h1 h2) ⟨z, by simpa using hz, rfl⟩
  set l := Real.log a
  set u := Real.log b
  have hlu : l < u := Real.log_lt_log ha0 hab
  set f : ℂ → ℂ := fun w => H (Complex.exp w)
  have hexpA : ∀ w ∈ verticalClosedStrip l u, Complex.exp w ∈ A := by
    intro w hw
    simp only [verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hw
    show r₁ ≤ ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ ≤ r₂
    rw [Complex.norm_exp]
    constructor
    · calc r₁ ≤ a := ha1
        _ = Real.exp l := (Real.exp_log ha0).symm
        _ ≤ Real.exp w.re := Real.exp_le_exp.mpr hw.1
    · calc Real.exp w.re ≤ Real.exp u := Real.exp_le_exp.mpr hw.2
        _ = b := Real.exp_log hb0
        _ ≤ r₂ := hb2
  have hdiff : DifferentiableOn ℂ f (verticalClosedStrip l u) := by
    intro w hw
    exact ((hH _ (hexpA w hw)).differentiableAt.comp w
      (Complex.differentiableAt_exp)).differentiableWithinAt
  have hclos : closure (verticalStrip l u) ⊆ verticalClosedStrip l u :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hd : DiffContOnCl ℂ f (verticalStrip l u) :=
    ⟨hdiff.mono (fun w hw => ⟨hw.1.le, hw.2.le⟩), (hdiff.mono hclos).continuousOn⟩
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip l u) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hK _ (hexpA w hw)
  have hla : ∀ w ∈ Complex.re ⁻¹' {l}, ‖f w‖ ≤ circleMax H a := by
    intro w hw
    have : w.re = l := hw
    exact hle a ha1 (by linarith) _ (by rw [Complex.norm_exp, this, Real.exp_log ha0])
  have hub : ∀ w ∈ Complex.re ⁻¹' {u}, ‖f w‖ ≤ circleMax H b := by
    intro w hw
    have : w.re = u := hw
    exact hle b (by linarith) hb2 _ (by rw [Complex.norm_exp, this, Real.exp_log hb0])
  have hθ : (Real.log r - l) / (u - l) = 1 - Real.log (b / r) / Real.log (b / a) := by
    have : Real.log b - Real.log a ≠ 0 := by linarith
    show (Real.log r - Real.log a) / (Real.log b - Real.log a) = _
    rw [Real.log_div hb0.ne' hr0.ne', Real.log_div hb0.ne' ha0.ne']
    field_simp; ring
  have hne : (Metric.sphere (0 : ℂ) r).Nonempty := ⟨(r : ℂ), by simp [abs_of_pos hr0]⟩
  apply csSup_le (hne.image _)
  rintro _ ⟨z, hz, rfl⟩
  have hzn : ‖z‖ = r := by simpa using hz
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; linarith
  set w := Complex.log z
  have hwre : w.re = Real.log r := by rw [Complex.log_re, hzn]
  have hw : w ∈ verticalClosedStrip l u := by
    simp only [verticalClosedStrip, Set.mem_preimage, Set.mem_Icc, hwre]
    exact ⟨Real.log_le_log ha0 har, Real.log_le_log hr0 hrb⟩
  have := norm_le_interp_of_mem_verticalClosedStrip' hlu hw hd hB hla hub
  have hfz : f w = H z := by simp [f, w, Complex.exp_log hz0]
  rw [hfz, hwre, hθ, sub_sub_cancel] at this
  exact this
end BPTThreeCircle
theorem solution (H : ℂ → ℂ) (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂)
    (hH : AnalyticOnNhd ℂ H {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}) :
    (∀ a r b : ℝ, r₁ ≤ a → a < b → b ≤ r₂ → a ≤ r → r ≤ b →
      circleMax H r ≤
        circleMax H a ^ (Real.log (b / r) / Real.log (b / a)) *
          circleMax H b ^ (1 - Real.log (b / r) / Real.log (b / a))) ∧
    (∀ r : ℝ, r₁ ≤ r → r ≤ r₂ →
      circleMax H r ≤
        circleMax H r₁ ^ (Real.log (r₂ / r) / Real.log (r₂ / r₁)) *
          circleMax H r₂ ^ (1 - Real.log (r₂ / r) / Real.log (r₂ / r₁))) :=
  ⟨fun a r b ha hab hb har hrb => BPTThreeCircle.key H r₁ r₂ h₁ hH a r b ha hab hb har hrb,
   fun r h1 h2 => BPTThreeCircle.key H r₁ r₂ h₁ hH r₁ r r₂ le_rfl h₁₂ le_rfl h1 h2⟩
