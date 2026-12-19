-- Prove2me | solution 1 for ReputationExit.chain_store_markov_refinement_matters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:49:45.935719+00:00
-- url     : https://prove2.me/submissions/41b265bd-e509-4c89-b5f7-3ce23c58ca59

import Theorems.hex_d1.hex_df.Thm_ReputationExit_proposition_4

set_option autoImplicit false



namespace ReputationExit.CMRAux

open Filter Topology ReputationExit ReputationExit.ChainStore

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    ε * (2 + K δ η) < K δ η ∧
    ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.seqPayoffs (fight δ ε η) 1 p).Nonempty ∧
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η ∧
      (game δ ε η).toEnv.lowerSeq (fight δ ε η) 1 p <
        (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p - (K δ η - ε * (2 + K δ η)) / 2 := by
  have hKpos : 0 < K δ η := by
    unfold K; apply div_pos _ hη; nlinarith [hδ.2]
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
  obtain ⟨_, _, h1, _, h3⟩ := proposition_4 δ ε η hδ hε hη hη3 hεs
  refine ⟨hgap, ?_⟩
  have hev3 := h3 hεb ((ε * (2 + K δ η) + K δ η) / 2) (by linarith)
  have hev1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hev3, hev1] with p hp hp1
  obtain ⟨hne, hlt⟩ := hp
  obtain ⟨hm, hlm, hus⟩ := h1 hεb p hp1
  refine ⟨hne, hm, by rw [hlm, hus], ?_⟩
  rw [hlm, hus]
  linarith

end ReputationExit.CMRAux


open ReputationExit ReputationExit.ChainStore Filter Topology in
theorem solution (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    ε * (2 + K δ η) < K δ η ∧
    ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.seqPayoffs (fight δ ε η) 1 p).Nonempty ∧
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η ∧
      (game δ ε η).toEnv.lowerSeq (fight δ ε η) 1 p <
        (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p - (K δ η - ε * (2 + K δ η)) / 2 :=
  ReputationExit.CMRAux.main δ ε η hδ hε hη hη3 hεb
