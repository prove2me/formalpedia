-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_growth_of_order_9b3e393fe678
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:46.909327+00:00
-- url     : https://prove2.me/submissions/ff406cdf-f406-443f-ac9f-ee19d0133610

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {g : ℂ → ℂ} {F : Set ℂ} (hF : F.Finite)
    (hd : ∀ t ∉ F, DifferentiableAt ℂ g t) {A B : ℝ} {d : ℕ}
    (hA : ∀ t ∉ F, ‖g t‖ ≤ A * (1 + ‖t‖) ^ d)
    (hB : ∀ᶠ t in 𝓝 (0 : ℂ), ‖g t‖ ≤ B * ‖t‖ ^ (d + 1)) :
    ∀ t ∉ F, g t = 0 := by
  set G : Set ℂ := insert 0 F with hG_def
  have hG : G.Finite := hF.insert 0
  set h : ℂ → ℂ := fun t => g t / t ^ (d + 1) with h_def
  have hdh : ∀ t ∉ G, DifferentiableAt ℂ h t := by
    intro t ht
    have ht0 : t ≠ 0 := fun e => ht (e ▸ Set.mem_insert 0 F)
    have htF : t ∉ F := fun e => ht (Set.mem_insert_of_mem 0 e)
    exact (hd t htF).div (differentiableAt_pow _) (pow_ne_zero _ ht0)
  set H : ℂ → ℂ := fun t => limUnder (𝓝[≠] t) h with H_def
  have hHh : ∀ t ∉ G, H t = h t := fun t ht =>
    ((hdh t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hloc : ∀ c : ℂ, ∃ r > 0, (∀ t ∈ ball c r, t ≠ c → t ∉ G) ∧
      BddAbove (norm ∘ h '' (ball c r \ {c})) := by
    intro c
    have hiso : (G \ {c})ᶜ ∈ 𝓝 c :=
      (hG.sdiff).isClosed.compl_mem_nhds (fun e => e.2 rfl)
    obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.1 hiso
    have hsep : ∀ t ∈ ball c r₁, t ≠ c → t ∉ G := fun t ht htc htG => hr₁s ht ⟨htG, htc⟩
    by_cases hc : c = 0
    · subst hc
      obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.mem_nhds_iff.1 hB
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
        fun t ht htc => hsep t (ball_subset_ball (min_le_left _ _) ht) htc, ⟨B, ?_⟩⟩
      rintro _ ⟨t, ⟨ht, htc⟩, rfl⟩
      have ht0 : t ≠ 0 := htc
      have hpos : 0 < ‖t‖ ^ (d + 1) := pow_pos (norm_pos_iff.2 ht0) _
      have hle : ‖g t‖ ≤ B * ‖t‖ ^ (d + 1) := hr₂s (ball_subset_ball (min_le_right _ _) ht)
      simp only [Function.comp, h_def, norm_div, norm_pow]
      rw [div_le_iff₀ hpos]
      exact hle
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
      refine ⟨min r₁ (‖c‖ / 2), lt_min hr₁ (by linarith),
        fun t ht htc => hsep t (ball_subset_ball (min_le_left _ _) ht) htc,
        ⟨|A| * (1 + 2 * ‖c‖) ^ d / (‖c‖ / 2) ^ (d + 1), ?_⟩⟩
      rintro _ ⟨t, ⟨ht, htc⟩, rfl⟩
      have htG := hsep t (ball_subset_ball (min_le_left _ _) ht) htc
      have htF : t ∉ F := fun e => htG (Set.mem_insert_of_mem 0 e)
      have hdist : ‖t - c‖ < ‖c‖ / 2 := by
        have h' := ball_subset_ball (min_le_right r₁ (‖c‖ / 2)) ht
        rwa [mem_ball, dist_eq_norm] at h'
      have hlow : ‖c‖ / 2 ≤ ‖t‖ := by
        have h' := norm_sub_norm_le c t
        rw [norm_sub_rev] at h'
        linarith
      have hup : ‖t‖ ≤ 2 * ‖c‖ := by
        have h' := norm_sub_norm_le t c
        linarith
      have hnum : ‖g t‖ ≤ |A| * (1 + 2 * ‖c‖) ^ d := by
        calc ‖g t‖ ≤ A * (1 + ‖t‖) ^ d := hA t htF
          _ ≤ |A| * (1 + ‖t‖) ^ d :=
              mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
          _ ≤ |A| * (1 + 2 * ‖c‖) ^ d := by gcongr
      simp only [Function.comp, h_def, norm_div, norm_pow]
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (pow_le_pow_left₀ (by positivity) hlow _)
  have hHd : Differentiable ℂ H := by
    intro c
    obtain ⟨r, hr, hsep, hbdd⟩ := hloc c
    have hdiffOn : DifferentiableOn ℂ h (ball c r \ {c}) := fun t ht =>
      (hdh t (hsep t ht.1 ht.2)).differentiableWithinAt
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hr)
      hdiffOn hbdd
    have heq : H =ᶠ[𝓝 c] Function.update h c (limUnder (𝓝[≠] c) h) := by
      filter_upwards [ball_mem_nhds c hr] with t ht
      by_cases htc : t = c
      · subst htc; simp [H_def]
      · rw [Function.update_of_ne htc, hHh t (hsep t ht htc)]
    exact (hupd.differentiableAt (ball_mem_nhds c hr)).congr_of_eventuallyEq heq
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).1 hG.isBounded
  have hfar : ∀ t : ℂ, max R 1 < ‖t‖ → ‖H t‖ ≤ |A| * 2 ^ d / ‖t‖ := by
    intro t ht
    have htG : t ∉ G := fun e => by
      have h' := hR e
      rw [mem_closedBall, dist_zero_right] at h'
      linarith [le_max_left R 1]
    have htF : t ∉ F := fun e => htG (Set.mem_insert_of_mem 0 e)
    have h1 : 1 < ‖t‖ := lt_of_le_of_lt (le_max_right R 1) ht
    have htpos : 0 < ‖t‖ := by linarith
    rw [hHh t htG]
    simp only [h_def, norm_div, norm_pow]
    rw [div_le_div_iff₀ (pow_pos htpos _) htpos]
    calc ‖g t‖ * ‖t‖ ≤ (|A| * (2 * ‖t‖) ^ d) * ‖t‖ := by
          gcongr
          calc ‖g t‖ ≤ A * (1 + ‖t‖) ^ d := hA t htF
            _ ≤ |A| * (1 + ‖t‖) ^ d :=
                mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
            _ ≤ |A| * (2 * ‖t‖) ^ d := by gcongr; linarith
      _ = |A| * 2 ^ d * ‖t‖ ^ (d + 1) := by ring
  have hbound : Bornology.IsBounded (Set.range H) := by
    have hK := (isCompact_closedBall (0 : ℂ) (max R 1)).image hHd.continuous
    refine (hK.isBounded.union (isBounded_closedBall (x := (0 : ℂ)) (r := |A| * 2 ^ d))).subset ?_
    rintro _ ⟨t, rfl⟩
    by_cases ht : ‖t‖ ≤ max R 1
    · exact Or.inl ⟨t, by simpa using ht, rfl⟩
    · push Not at ht
      refine Or.inr ?_
      rw [mem_closedBall, dist_zero_right]
      have h1 : 1 ≤ ‖t‖ := le_trans (le_max_right R 1) ht.le
      calc ‖H t‖ ≤ |A| * 2 ^ d / ‖t‖ := hfar t ht
        _ ≤ |A| * 2 ^ d / 1 := by gcongr
        _ = _ := div_one _
  have hconst : ∀ t, H t = H 0 := fun t => hHd.apply_eq_apply_of_bounded hbound t 0
  have hH0 : H 0 = 0 := by
    have hle : ∀ N : ℕ, max R 1 < N → ‖H 0‖ ≤ |A| * 2 ^ d / N := by
      intro N hN
      rw [← hconst N]
      have h' := hfar (N : ℂ) (by rw [Complex.norm_natCast]; exact hN)
      rwa [Complex.norm_natCast] at h'
    have htend := tendsto_const_div_atTop_nhds_zero_nat (|A| * 2 ^ d)
    have hev : ∀ᶠ N : ℕ in atTop, ‖H 0‖ ≤ |A| * 2 ^ d / N := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max R 1)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      exact hle N (lt_of_lt_of_le hN₀ (by exact_mod_cast hN))
    exact norm_le_zero_iff.1 (ge_of_tendsto htend hev)
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have h' := hB.self_of_nhds
    simp only [norm_zero, zero_pow (Nat.succ_ne_zero d), mul_zero] at h'
    exact norm_le_zero_iff.1 h'
  have htG : t ∉ G := by
    rintro (e | e)
    · exact ht0 e
    · exact ht e
  have h' := hHh t htG
  rw [hconst t, hH0] at h'
  have hp : t ^ (d + 1) ≠ 0 := pow_ne_zero _ ht0
  have h'' : g t / t ^ (d + 1) = 0 := h'.symm
  exact (div_eq_zero_iff.1 h'').resolve_right hp
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
