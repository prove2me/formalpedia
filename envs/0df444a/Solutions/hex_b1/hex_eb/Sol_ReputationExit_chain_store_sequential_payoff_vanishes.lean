-- Prove2me | solution 1 for ReputationExit.chain_store_sequential_payoff_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:05:59.895476+00:00
-- url     : https://prove2.me/submissions/6e6ca19c-432a-4337-b3ca-59bbeee961aa

import Theorems.hex_d1.hex_df.Thm_ReputationExit_proposition_4

set_option autoImplicit false



namespace ReputationExit.CSLAux

open Filter Topology ReputationExit ReputationExit.ChainStore

theorem main (δ η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : (2 : ℝ) / 3 ≤ 1 - η) :
    2 < K δ η ∧ 0 < epsilonBar δ η ∧
    ∀ ζ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.seqPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerSeq (fight δ ε η) 1 p < ζ ∧
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η := by
  have hK2 : 2 < K δ η := by
    unfold K
    rw [lt_div_iff₀ hη]
    have : η ≤ 1 / 3 := by linarith
    nlinarith [hδ.2]
  have hKpos : 0 < K δ η := by linarith
  have hbar : 0 < epsilonBar δ η := by
    unfold epsilonBar
    have : 2 / K δ η < 1 := by rw [div_lt_one hKpos]; exact hK2
    linarith
  refine ⟨hK2, hbar, fun ζ hζ => ⟨min (epsilonBar δ η) (ζ / (2 + K δ η)),
    lt_min hbar (by positivity), fun ε hε => ?_⟩⟩
  obtain ⟨hε0, hεm⟩ := hε
  have hεb : ε < epsilonBar δ η := lt_of_lt_of_le hεm (min_le_left _ _)
  have hεz : ε < ζ / (2 + K δ η) := lt_of_lt_of_le hεm (min_le_right _ _)
  have hlow : ε * (2 + K δ η) < ζ := by
    rw [lt_div_iff₀ (by linarith)] at hεz; exact hεz
  have hgap : ε * (2 + K δ η) < K δ η := by
    unfold epsilonBar at hεb
    have h1 : ε * (2 + K δ η) < (1 - 2 / K δ η) * (2 + K δ η) :=
      mul_lt_mul_of_pos_right hεb (by linarith)
    have h2 : (1 - 2 / K δ η) * (2 + K δ η) = K δ η - 4 / K δ η := by
      field_simp; ring
    have h3 : 0 < 4 / K δ η := by positivity
    linarith
  have hεs : ε < epsilonS δ η := by
    unfold epsilonS
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨_, _, h1, _, h3⟩ := proposition_4 δ ε η hδ hε0 hη hη3 hεs
  have hev3 := h3 hεb ζ hlow
  have hev1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hev3, hev1] with p hp hp1
  obtain ⟨hne, hlt⟩ := hp
  obtain ⟨hm, hlm, hus⟩ := h1 hεb p hp1
  exact ⟨hne, hlt, hm, by rw [hlm, hus]⟩

end ReputationExit.CSLAux


open ReputationExit ReputationExit.ChainStore Filter Topology in
theorem solution (δ η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : (2 : ℝ) / 3 ≤ 1 - η) :
    2 < K δ η ∧ 0 < epsilonBar δ η ∧
    ∀ ζ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.seqPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerSeq (fight δ ε η) 1 p < ζ ∧
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η :=
  ReputationExit.CSLAux.main δ η hδ hη hη3
