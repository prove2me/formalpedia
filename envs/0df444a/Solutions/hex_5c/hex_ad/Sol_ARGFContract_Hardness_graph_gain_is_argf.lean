-- Prove2me | solution 1 for ARGFContract.Hardness.graph_gain_is_argf
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:30:40.042338+00:00
-- url     : https://prove2.me/submissions/ab09f7fd-c0b5-4549-9b32-bd13db8cfc55

import Definitions.hex_90.hex_9c.Def_ARGFContract_Hardness_RankConstruction

section
namespace ARGFContract.Dev.P1
open ARGFContract.Hardness Finset

theorem h_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : 0 ≤ independentGain G S := by
  unfold independentGain; split_ifs <;> positivity

theorem h_le_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : independentGain G S ≤ 1 := by
  unfold independentGain; split_ifs
  · have : (S.card : ℚ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ S)
    rw [div_le_one (by exact_mod_cast hn)]; exact this
  · exact zero_le_one

theorem h_eq_of_max {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : G.IsIndepSet (S : Set (Fin n))) :
    independentGain G S = (S.card : ℚ) / n := by
  unfold independentGain; rw [if_pos h]

theorem h_subadd {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    independentGain G (A ∪ B) ≤ independentGain G A + independentGain G B := by
  by_cases hU : G.IsIndepSet ((A ∪ B : Finset (Fin n)) : Set (Fin n))
  · have hA : G.IsIndepSet (A : Set (Fin n)) := Set.Pairwise.mono (show ((A : Finset (Fin n)) : Set (Fin n)) ⊆ ((A ∪ B : Finset (Fin n)) : Set (Fin n)) by simp) hU
    have hB : G.IsIndepSet (B : Set (Fin n)) := Set.Pairwise.mono (show ((B : Finset (Fin n)) : Set (Fin n)) ⊆ ((A ∪ B : Finset (Fin n)) : Set (Fin n)) by simp) hU
    rw [h_eq_of_max G _ hU, h_eq_of_max G _ hA, h_eq_of_max G _ hB, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_union_le A B
  · have : independentGain G (A ∪ B) = 0 := by unfold independentGain; rw [if_neg hU]
    rw [this]; exact add_nonneg (h_nonneg G A) (h_nonneg G B)


end ARGFContract.Dev.P1
end

section
namespace ARGFContract.Dev.P2
open ARGFContract.Hardness Finset ARGFContract.Dev.P1

theorem rank_nonneg {n : ℕ} (i : Fin n) : 0 ≤ rankCompetency i := by
  unfold rankCompetency
  have : (i.val : ℚ) ≤ n := by exact_mod_cast i.isLt.le
  apply div_nonneg (by linarith) (by positivity)

theorem rank_le {n : ℕ} (hn : 0 < n) (i : Fin n) : rankCompetency i ≤ 1 / (2 * n) := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  unfold rankCompetency
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0:ℚ) ≤ i.val := by positivity
  nlinarith [sq_nonneg (n:ℚ)]

theorem eps_pos {n : ℕ} (hn : 0 < n) : 0 < epsilon n := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  unfold epsilon; positivity

theorem eps_le {n : ℕ} (hn : 0 < n) : epsilon n ≤ 1 / 4 := by
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  unfold epsilon
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem gain_bounds {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    0 ≤ graphGain G S ∧ graphGain G S ≤ 1 := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have h0 := h_nonneg G S
  have h1 := h_le_one hn G S
  have he := eps_pos hn
  have he2 := eps_le hn
  unfold graphGain
  have hs : 0 ≤ ∑ i ∈ S, rankCompetency i := Finset.sum_nonneg (fun i _ => rank_nonneg i)
  have hs2 : ∑ i ∈ S, rankCompetency i ≤ S.card * (1 / (2 * (n:ℚ))) := by
    calc ∑ i ∈ S, rankCompetency i ≤ ∑ i ∈ S, (1 / (2 * (n:ℚ))) := Finset.sum_le_sum (fun i _ => rank_le hn i)
      _ = _ := by simp
  have hc : (S.card : ℚ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ S)
  have : (S.card : ℚ) * (1 / (2 * (n:ℚ))) ≤ 1 / 2 := by
    calc (S.card : ℚ) * (1 / (2 * (n:ℚ))) ≤ n * (1 / (2 * (n:ℚ))) := by gcongr
      _ = 1/2 := by field_simp
  constructor
  · have := mul_nonneg he.le h0; linarith
  · have := mul_le_mul_of_nonneg_left h1 he.le; linarith

theorem gain_empty {n : ℕ} (G : SimpleGraph (Fin n)) : graphGain G ∅ = 0 := by
  unfold graphGain independentGain
  simp

theorem gain_subadd {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    graphGain G (A ∪ B) ≤ graphGain G A + graphGain G B := by
  have he := eps_pos hn
  unfold graphGain
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := rankCompetency)
  have h2 : 0 ≤ ∑ i ∈ A ∩ B, rankCompetency i := Finset.sum_nonneg (fun i _ => rank_nonneg i)
  have h3 := mul_le_mul_of_nonneg_left (h_subadd G A B) he.le
  linarith

theorem gain_mono {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (i j : Fin n) (S : Finset (Fin n))
    (hi : i ∉ S) (hj : j ∉ S) (hp : rankCompetency j ≤ rankCompetency i) :
    graphGain G (insert j S) ≤ graphGain G (insert i S) := by
  by_cases hij : i = j
  · subst hij; exact le_refl _
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have he := eps_pos hn
  have hlt : (i.val : ℚ) + 1 ≤ j.val := by
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hle : (i.val : ℚ) ≤ j.val := by
      unfold rankCompetency at hp
      rw [div_le_div_iff_of_pos_right (by positivity)] at hp
      linarith
    have : i.val < j.val := lt_of_le_of_ne (by exact_mod_cast hle) ‹_›
    exact_mod_cast this
  have hd : rankCompetency j + 1 / (2 * (n:ℚ)^2) ≤ rankCompetency i := by
    unfold rankCompetency
    rw [← sub_nonneg]
    have : (n:ℚ) - i.val - (n - j.val) ≥ 1 := by linarith
    have e : (n - i.val) / (2 * (n:ℚ)^2) - ((n - j.val) / (2 * (n:ℚ)^2) + 1 / (2 * (n:ℚ)^2)) =
      ((n:ℚ) - i.val - (n - j.val) - 1) / (2 * (n:ℚ)^2) := by ring
    rw [e]; apply div_nonneg (by linarith) (by positivity)
  have hhj := h_le_one hn G (insert j S)
  have hhi := h_nonneg G (insert i S)
  have he2 : epsilon n = 1 / (4 * (n:ℚ)^2) := rfl
  unfold graphGain
  rw [Finset.sum_insert hi, Finset.sum_insert hj]
  have h5 : epsilon n * independentGain G (insert j S) ≤ epsilon n := by
    have := mul_le_mul_of_nonneg_left hhj he.le; linarith
  have h6 : 0 ≤ epsilon n * independentGain G (insert i S) := mul_nonneg he.le hhi
  have h7 : 1 / (2 * (n:ℚ)^2) = 2 * epsilon n := by rw [he2]; field_simp; ring
  linarith

theorem chk_graph_gain_is_argf {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    IsARGF (fun i => (rankCompetency i : ℝ)) (fun S => (graphGain G S : ℝ)) := by
  refine ⟨?_, fun S => ?_, fun A B => ?_, fun i j S hi hj hp => ?_⟩
  · simp [gain_empty]
  · have := gain_bounds hn G S
    exact ⟨by simpa using (Rat.cast_nonneg (K := ℝ)).mpr this.1, by show ((graphGain G S : ℚ) : ℝ) ≤ 1; exact_mod_cast this.2⟩
  · show ((graphGain G (A ∪ B) : ℚ) : ℝ) ≤ (graphGain G A : ℚ) + (graphGain G B : ℚ)
    exact_mod_cast gain_subadd hn G A B
  · have hp' : rankCompetency j ≤ rankCompetency i := by
      have : ((rankCompetency j : ℚ) : ℝ) ≤ ((rankCompetency i : ℚ) : ℝ) := hp
      exact_mod_cast this
    show ((graphGain G (insert j S) : ℚ) : ℝ) ≤ (graphGain G (insert i S) : ℚ)
    exact_mod_cast gain_mono hn G i j S hi hj hp'

end ARGFContract.Dev.P2
end

theorem solution : type_of% @ARGFContract.Dev.P2.chk_graph_gain_is_argf := @ARGFContract.Dev.P2.chk_graph_gain_is_argf
