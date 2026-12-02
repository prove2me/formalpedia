-- Prove2me | solution 1 for ARGFContract.Hardness.approximation_transfer
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:30:40.59416+00:00
-- url     : https://prove2.me/submissions/0b5afc85-24a1-4440-a5c1-c524bb8ea7e1

import Definitions.hex_90.hex_9c.Def_ARGFContract_Hardness_RankConstruction
import Theorems.hex_df.hex_e3.Thm_ARGFContract_Hardness_net_utility_eq_eps_h

section
namespace ARGFContract.Dev.P1
open ARGFContract.Hardness Finset

theorem indep_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : G.IsIndepSet (S : Set (Fin n))) :
    S.card ≤ G.indepNum := h.card_le_indepNum

theorem h_eq_of_max {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : G.IsIndepSet (S : Set (Fin n))) :
    independentGain G S = (S.card : ℚ) / n := by
  unfold independentGain; rw [if_pos h]

end ARGFContract.Dev.P1
end

section
namespace ARGFContract.Dev.P2
open ARGFContract.Hardness Finset ARGFContract.Dev.P1

theorem eps_pos {n : ℕ} (hn : 0 < n) : 0 < epsilon n := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  unfold epsilon; positivity

end ARGFContract.Dev.P2
end

section
namespace ARGFContract.Dev.P3
open ARGFContract.Hardness Finset ARGFContract.Dev.P1 ARGFContract.Dev.P2

theorem chk_approximation_transfer {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (α : ℝ) (hα : 0 < α) (S : Finset (Fin n))
    (happrox : α * (netUtility (graphGain G) rankCompetency S : ℝ) ≥
      (maxSubset (fun T => netUtility (graphGain G) rankCompetency T) : ℝ)) :
    G.IsIndepSet (S : Set (Fin n)) ∧ α * (S.card : ℝ) ≥ (G.indepNum : ℝ) := by
  obtain ⟨-, h2, h3⟩ := ARGFContract.Hardness.net_utility_eq_eps_h hn G
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have he := eps_pos hn
  have heR : (0:ℝ) < (epsilon n : ℝ) := by exact_mod_cast he
  rw [h2 S] at happrox
  have hmax : (maxSubset (fun T => netUtility (graphGain G) rankCompetency T) : ℝ)
      = (epsilon n : ℝ) * ((G.indepNum : ℝ) / n) := by
    rw [h3]; push_cast; ring
  rw [hmax] at happrox
  have hind : G.IsIndepSet (S : Set (Fin n)) := by
    by_contra hnot
    have h0 : independentGain G S = 0 := by unfold independentGain; rw [if_neg hnot]
    rw [h0] at happrox
    simp at happrox
    have h1 : (1 : ℕ) ≤ G.indepNum := by
      have := (indep_card_le G {⟨0, hn⟩} (by simp [SimpleGraph.isIndepSet_iff]))
      simpa using this
    have h1R : (1:ℝ) ≤ G.indepNum := by exact_mod_cast h1
    have : 0 < (epsilon n : ℝ) * ((G.indepNum : ℝ) / n) := by positivity
    linarith
  refine ⟨hind, ?_⟩
  rw [h_eq_of_max G S hind] at happrox
  push_cast at happrox
  have : (epsilon n : ℝ) / n * ((G.indepNum : ℝ)) ≤ (epsilon n : ℝ) / n * (α * S.card) := by
    have e1 : (epsilon n : ℝ) * ((G.indepNum : ℝ) / n) = (epsilon n : ℝ) / n * G.indepNum := by ring
    have e2 : α * ((epsilon n : ℝ) * ((S.card : ℝ) / n)) = (epsilon n : ℝ) / n * (α * S.card) := by ring
    linarith
  exact le_of_mul_le_mul_left this (by positivity)

end ARGFContract.Dev.P3
end

theorem solution : type_of% @ARGFContract.Dev.P3.chk_approximation_transfer := @ARGFContract.Dev.P3.chk_approximation_transfer
