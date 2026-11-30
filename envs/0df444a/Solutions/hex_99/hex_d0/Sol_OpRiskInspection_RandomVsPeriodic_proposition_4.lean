-- Prove2me | solution 1 for OpRiskInspection.RandomVsPeriodic.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:56.131469+00:00
-- url     : https://prove2.me/submissions/688afcb0-a4f0-4886-bb10-74d1887f4550

import Theorems.hex_c7.hex_1a.Thm_OpRiskInspection_RandomVsPeriodic_norm_crossing_K
import Theorems.hex_3b.hex_41.Thm_OpRiskInspection_RandomVsPeriodic_random_value_char
import Theorems.hex_9c.hex_25.Thm_OpRiskInspection_RandomVsPeriodic_periodic_value_char

open OpRiskInspection.RandomVsPeriodic

theorem solution (p : Params) (hp : Standing p) :
    ∃ KRD : ℝ,
      (∀ K, 0 < K → K < KRD →
        ∃ xD, Achievable p K periodicLaw xD ∧
          ∀ xR, Achievable p K randomLaw xR → xR < xD) ∧
      (∀ K, 0 < K → KRD < K →
        ∃ xR, Achievable p K randomLaw xR ∧
          ∀ xD, Achievable p K periodicLaw xD → xD < xR) := by
  have hr := hp.hr
  have hc := hp.hc
  have hβ : 1 < betaN p := by
    have h1 := hp.asm1a
    unfold betaN
    rw [lt_div_iff₀ (mul_pos hc hr)]
    rw [lt_div_iff₀ hr] at h1
    linarith
  obtain ⟨k₀, hlow, hhigh⟩ := norm_crossing_K (betaN p) hβ
  refine ⟨k₀ * p.c / p.r, ?_, ?_⟩
  · intro K hK hKlt
    have hk : 0 < K * p.r / p.c := by positivity
    have hklt : K * p.r / p.c < k₀ := by
      rw [div_lt_iff₀ hc]
      rw [lt_div_iff₀ hr] at hKlt
      linarith
    obtain ⟨ε, hε, hbest⟩ := hlow _ hk hklt
    refine ⟨_, (periodic_value_char p hp K hK).2 ε hε, ?_⟩
    intro xR hxR
    obtain ⟨ε', hε', hle⟩ := (random_value_char p hp K hK).1 xR hxR
    refine lt_of_le_of_lt hle ?_
    apply div_lt_div_of_pos_right _ hr
    have := hbest ε' hε'
    nlinarith
  · intro K hK hKlt
    have hk : 0 < K * p.r / p.c := by positivity
    have hklt : k₀ < K * p.r / p.c := by
      rw [lt_div_iff₀ hc]
      rw [div_lt_iff₀ hr] at hKlt
      linarith
    obtain ⟨ε, hε, hbest⟩ := hhigh _ hk hklt
    refine ⟨_, (random_value_char p hp K hK).2 ε hε, ?_⟩
    intro xD hxD
    obtain ⟨ε', hε', hle⟩ := (periodic_value_char p hp K hK).1 xD hxD
    refine lt_of_le_of_lt hle ?_
    apply div_lt_div_of_pos_right _ hr
    have := hbest ε' hε'
    nlinarith
