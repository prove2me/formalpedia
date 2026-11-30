-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:31:05.926636+00:00
-- url     : https://prove2.me/submissions/3ac03b98-16f4-407d-94d6-aee5d79c2495

import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Theorems.hex_b7.hex_fe.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_of_not
import Theorems.hex_66.hex_f5.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_cont_circ
import Theorems.hex_b5.hex_58.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_ge
import Theorems.hex_78.hex_63.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_usc
import Theorems.hex_12.hex_16.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_bdd
import Theorems.hex_31.hex_6e.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_avg_lim
import Theorems.hex_04.hex_23.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_psh_line
import Theorems.hex_9a.hex_69.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_smg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology MeasureTheory
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open ReciprocityTheory.AnForm.A
variable {D : ℕ} {U : Set (Fin D → ℂ)} {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {C κ : ℝ}
variable (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) (hc : ContinuousOn u (U \ coordDiv S))
    (hpsh : IsPsh (U \ coordDiv S) u)
    (hg : ∀ z ∈ U \ coordDiv S, u z ≤ C * log (exp 1 + ∑ i ∈ S, log ‖z i‖⁻¹))
include hU hU1 hc hpsh hg
namespace ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
theorem _root_.solution {z w : Fin D → ℂ} (hzA : z ∉ coordDiv S)
    (hD : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z + ζ • w ∈ U) :
    vext U S u κ z ≤ circleAverage (fun ζ => vext U S u κ (z + ζ • w)) 0 1 := by
  set Fs : Finset ℂ := (S.filter (fun i => w i ≠ 0)).image (fun i => -z i / w i) with hFs
  have hnotA : ∀ ζ : ℂ, ζ ∉ Fs → z + ζ • w ∉ coordDiv S := by
    rintro ζ hζ ⟨i, hi, h0⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    by_cases hw : w i = 0
    · rw [hw, mul_zero, add_zero] at h0
      exact hzA ⟨i, hi, h0⟩
    · apply hζ
      rw [hFs, Finset.mem_image]
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hw⟩, (div_eq_iff hw).2 (by linear_combination -h0)⟩
  have h0F : (0 : ℂ) ∉ Fs := by
    rw [hFs, Finset.mem_image]
    rintro ⟨i, hi, h0⟩
    obtain ⟨hiS, hw⟩ := Finset.mem_filter.1 hi
    rw [div_eq_zero_iff, neg_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hzA ⟨i, hiS, h0⟩
    · exact hw h0
  set g : ℂ → ℝ := fun ζ => vext U S u κ (z + ζ • w) with hgdef
  set Dk := (fun ζ : ℂ => z + ζ • w) '' closedBall 0 1 with hDkdef
  have hDk : IsCompact Dk := (isCompact_closedBall _ _).image (by fun_prop)
  have hDkU : Dk ⊆ U := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ (mem_closedBall_zero_iff.1 hζ)
  obtain ⟨M, hM⟩ := vext_bdd (κ := κ) hU hU1 hc hpsh hg hDk hDkU
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 ∧ ∀ f ∈ Fs, ‖f‖ < r ∨ 1 ≤ ‖f‖ := by
    have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
    have h2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
    have h3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ f ∈ Fs, ‖f‖ < r ∨ 1 ≤ ‖f‖ := by
      rw [eventually_all_finset]
      intro f _
      by_cases hf : ‖f‖ < 1
      · exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hf)).mono fun r hr => Or.inl hr
      · exact Eventually.of_forall fun r => Or.inr (not_lt.1 hf)
    filter_upwards [h1, h2, h3] with r a b c using ⟨a, b, c⟩
  have hsm : ∀ r, 0 < r → r < 1 → (∀ f ∈ Fs, ‖f‖ < r ∨ 1 ≤ ‖f‖) →
      g 0 ≤ circleAverage g 0 r := by
    intro r hr0 hr1 hrF
    set F := Fs.filter (fun f => ‖f‖ < r) with hF
    have hinV : ∀ ζ ∈ closedBall (0 : ℂ) r, ζ ∉ F → z + ζ • w ∈ U \ coordDiv S := by
      intro ζ hζ hζF
      have hζn := mem_closedBall_zero_iff.1 hζ
      refine ⟨hD ζ (by linarith), hnotA ζ fun hζs => ?_⟩
      rcases hrF ζ hζs with h | h
      · exact hζF (Finset.mem_filter.2 ⟨hζs, h⟩)
      · linarith
    have hgeq : ∀ ζ ∈ closedBall (0 : ℂ) r, ζ ∉ F → g ζ = max (u (z + ζ • w)) (-κ) := by
      intro ζ hζ hζF
      simp only [hgdef]
      exact vext_of_not (hinV ζ hζ hζF).2
    have hcont : ContinuousOn g (closedBall 0 r \ ↑F) := by
      have : ContinuousOn (fun ζ : ℂ => max (u (z + ζ • w)) (-κ)) (closedBall 0 r \ ↑F) :=
        (hc.comp (by fun_prop : Continuous fun ζ : ℂ => z + ζ • w).continuousOn
          (fun ζ hζ => hinV ζ hζ.1 hζ.2)).sup continuousOn_const
      exact this.congr fun ζ hζ => hgeq ζ hζ.1 hζ.2
    have hsub : ∀ a s, 0 < s → closedBall a s ⊆ ball (0 : ℂ) r \ ↑F →
        g a ≤ circleAverage g a s := by
      intro a s hs hsub'
      have hin : ∀ ζ ∈ closedBall a s, z + ζ • w ∈ U \ coordDiv S := fun ζ hζ =>
        hinV ζ (ball_subset_closedBall (hsub' hζ).1) (hsub' hζ).2
      obtain ⟨hi, hm⟩ := psh_line hpsh z w hs hin
      have hgc : CircleIntegrable g a s := by
        refine ContinuousOn.circleIntegrable hs.le (hcont.mono fun ζ hζ => ?_)
        have := hsub' (sphere_subset_closedBall hζ)
        exact ⟨ball_subset_closedBall this.1, this.2⟩
      have ha := hsub' (mem_closedBall_self hs.le)
      rw [hgeq a (ball_subset_closedBall ha.1) ha.2]
      refine max_le (hm.trans (circleAverage_mono hi hgc fun ζ hζ => ?_)) ?_
      · rw [abs_of_pos hs] at hζ
        have := hsub' (sphere_subset_closedBall hζ)
        rw [hgeq ζ (ball_subset_closedBall this.1) this.2]
        exact le_max_left _ _
      · calc -κ = circleAverage (fun _ => -κ) a s := (circleAverage_const _ _ _).symm
          _ ≤ circleAverage g a s := circleAverage_mono
              (continuousOn_const.circleIntegrable hs.le) hgc fun ζ hζ => by
              rw [abs_of_pos hs] at hζ
              have := hsub' (sphere_subset_closedBall hζ)
              rw [hgeq ζ (ball_subset_closedBall this.1) this.2]
              exact le_max_right _ _
    refine smg hr0 ?_ ?_ hcont ⟨M, fun ζ hζ => hM _ ⟨ζ, ?_, rfl⟩⟩ hsub
    · intro h; exact h0F (Finset.mem_filter.1 h).1
    · intro f hf; exact mem_ball_zero_iff.2 (Finset.mem_filter.1 hf).2
    · have := mem_closedBall_zero_iff.1 hζ.1
      exact mem_closedBall_zero_iff.2 (by linarith)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hPK : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ θ, z + circleMap 0 r θ • w ∈ Dk := by
    filter_upwards [hev] with r hr θ
    refine ⟨circleMap 0 r θ, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2.1.le
  have hP0K : ∀ θ, z + circleMap 0 1 θ • w ∈ Dk := fun θ =>
    ⟨circleMap 0 1 θ, mem_closedBall_zero_iff.2 (by rw [norm_circleMap_zero]; simp), rfl⟩
  have hlimP : ∀ θ, Tendsto (fun r : ℝ => z + circleMap 0 r θ • w) (𝓝[<] 1)
      (𝓝 (z + circleMap 0 1 θ • w)) := by
    intro θ
    have hc1 : Continuous fun r : ℝ => circleMap 0 r θ := by
      show Continuous fun r : ℝ => (0 : ℂ) + (r : ℂ) * Complex.exp (θ * Complex.I)
      fun_prop
    exact ((continuous_const.add (hc1.smul continuous_const)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hlim := avg_lim (vext_usc (κ := κ) hU hU1 hc hpsh hg) hDkU
    (fun y hy => vext_ge hU hU1 hc hpsh hg (hDkU hy)) hM
    (fun r θ => z + circleMap 0 r θ • w) (fun θ => z + circleMap 0 1 θ • w)
    (Eventually.of_forall fun r => cont_circ z w r) (cont_circ z w 1) hPK hP0K hlimP
    (ε := 2 * π * ε) (by positivity)
  obtain ⟨r, h1, h2⟩ := (hlim.and hev).exists
  have key : ∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 r θ) ≤
      (∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 1 θ)) + 2 * π * ε := h1
  have hs := hsm r h2.1 h2.2.1 h2.2.2
  have e0 : g 0 = vext U S u κ z := by simp [hgdef]
  rw [e0, circleAverage_def, smul_eq_mul] at hs
  rw [circleAverage_def, smul_eq_mul]
  have hpi : 0 < (2 * π)⁻¹ := by positivity
  calc vext U S u κ z ≤ _ := hs
    _ ≤ (2 * π)⁻¹ * ((∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 1 θ)) + 2 * π * ε) :=
        mul_le_mul_of_nonneg_left key hpi.le
    _ = _ := by
        rw [mul_add]
        congr 1
        field_simp
end ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
