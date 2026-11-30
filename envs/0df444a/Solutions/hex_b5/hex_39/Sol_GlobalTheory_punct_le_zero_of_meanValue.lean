-- Prove2me | solution 1 for GlobalTheory.punct_le_zero_of_meanValue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:23.358858+00:00
-- url     : https://prove2.me/submissions/bc9b4dcf-271e-430f-a4b9-e92272ad7c59

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_4b.hex_73.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtA
import Definitions.hex_79.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDisc
import Theorems.hex_f9.hex_ad.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_mp_core
import Theorems.hex_81.hex_be.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_pert_continuousOn
import Theorems.hex_8d.hex_c7.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_pert_submean


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
open GlobalTheory
open Real InnerProductSpace ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
namespace GlobalTheory
theorem _root_.solution {u : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn u (closedBall 0 R \ {0}))
    (hs : ∀ ζ ∈ sphere (0 : ℂ) R, u ζ = 0)
    (hm : ∀ a s, 0 < s → closedBall a s ⊆ ball (0 : ℂ) R \ {0} → circleAverage u a s = u a)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → u z ≤ K - ε * log ‖z‖)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) (hw0 : w ≠ 0) : u w ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  set γ := u w with hγ
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwR : ‖w‖ < R := mem_ball_zero_iff.1 hw
  set L := log R - log ‖w‖ with hL
  set ε := γ / (4 * (|L| + 1)) with hε
  set δ := γ / (4 * (R ^ 2 + 1)) with hδ
  have hε0 : 0 < ε := by positivity
  have hδ0 : 0 < δ := by positivity
  have hεL : ε * L < γ / 4 := by
    have : ε * (|L| + 1) = γ / 4 := by rw [hε]; field_simp
    nlinarith [le_abs_self L]
  have hδr : δ * R ^ 2 < γ / 4 := by
    have : δ * (R ^ 2 + 1) = γ / 4 := by rw [hδ]; field_simp
    nlinarith
  set E : Finset ℂ := {0} with hE
  have hEc : (↑E : Set ℂ) = {0} := by simp [hE]
  set k : ℂ → ℝ := fun ζ => u ζ + pert E 0 ε δ ζ with hk
  have hpe : ∀ ζ, pert E 0 ε δ ζ = ε * log ‖ζ‖ + δ * ‖ζ‖ ^ 2 := by
    intro ζ; simp [pert, hE]
  have hkw : k w = γ + ε * log ‖w‖ + δ * ‖w‖ ^ 2 := by
    simp only [hk, hpe, hγ]; ring
  obtain ⟨K, hK⟩ := hg (ε / 2) (by positivity)
  set T := k w - K - δ * R ^ 2 with hT
  refine mp_core (k := k) (c := 0) (ζ0 := w) (r := R) (E := E) (η := exp (2 * T / ε))
    (ball_subset_closedBall hw) (by simp [hE, hw0]) (exp_pos _) ?_ ?_ ?_ ?_
  · rw [hEc]
    refine hc.add ((pert_continuousOn E 0 ε δ).mono ?_)
    intro x hx; rw [hEc]; exact hx.2
  · intro ζ hζ
    have hn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.1 hζ
    simp only [hk, hpe, hs ζ hζ, hn]
    have : ε * log R = ε * L + ε * log ‖w‖ := by rw [hL]; ring
    have : 0 ≤ δ * ‖w‖ ^ 2 := by positivity
    linarith
  · intro e he ζ hζ hd0 hd
    rw [hEc] at hζ
    have he0 : e = 0 := by simpa [hE] using he
    subst he0
    have hζ0 : ζ ≠ 0 := hζ.2
    have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    rw [dist_zero_right] at hd
    have hlog : log ‖ζ‖ < 2 * T / ε := (log_lt_iff_lt_exp hζn).2 hd
    have h1 : (ε / 2) * log ‖ζ‖ < T := by
      have := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < ε / 2)
      have e : ε / 2 * (2 * T / ε) = T := by field_simp
      linarith
    have hu := hK ζ hζ.1 hζ0
    have hq : ‖ζ‖ ^ 2 ≤ R ^ 2 := by
      have := mem_closedBall_zero_iff.1 hζ.1
      gcongr
    have hq' : δ * ‖ζ‖ ^ 2 ≤ δ * R ^ 2 := mul_le_mul_of_nonneg_left hq hδ0.le
    have hkζ : k ζ = u ζ + (ε * log ‖ζ‖ + δ * ‖ζ‖ ^ 2) := by simp only [hk, hpe]
    rw [hkζ]
    have : ε * log ‖ζ‖ = (ε / 2) * log ‖ζ‖ + (ε / 2) * log ‖ζ‖ := by ring
    linarith
  · intro a s hs0 hsub
    rw [hEc] at hsub
    have ha0 : a ∉ E := by
      rw [← Finset.mem_coe, hEc]; exact (hsub (mem_closedBall_self hs0.le)).2
    have hFs : ∀ f ∈ E, f ∉ sphere a s := by
      intro f hf hfs
      rw [← Finset.mem_coe, hEc] at hf
      exact (hsub (sphere_subset_closedBall hfs)).2 hf
    obtain ⟨hpi, hpm⟩ := pert_submean (c := 0) (δ := δ) hs0 hε0.le ha0 hFs
    have hsB : sphere a |s| ⊆ closedBall (0 : ℂ) R \ {0} := by
      rw [abs_of_pos hs0]
      intro x hx
      have := hsub (sphere_subset_closedBall hx)
      exact ⟨ball_subset_closedBall this.1, this.2⟩
    have hui : CircleIntegrable u a s := (hc.mono hsB).circleIntegrable'
    have hav : circleAverage k a s = circleAverage u a s + circleAverage (pert E 0 ε δ) a s :=
      circleAverage_fun_add hui hpi
    rw [hav, hm a s hs0 hsub]
    have : 0 < δ * s ^ 2 := by positivity
    simp only [hk]
    linarith
end GlobalTheory
