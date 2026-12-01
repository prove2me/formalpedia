-- Prove2me | solution 1 for FlowAllocationGames.UnitRanking.deviation_chain_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:23:40.013917+00:00
-- url     : https://prove2.me/submissions/f2f8332c-52f3-467c-a52a-be116407f530

import Mathlib
import Theorems.hex_cf.hex_22.Thm_FlowAllocationGames_UnitRanking_clearing_isFeasible_greatest
import Definitions.hex_3a.hex_bd.Def_FlowAllocationGames_UnitRanking_Game
import Definitions.hex_74.hex_07.Def_FlowAllocationGames_UnitRanking_Profile
import Definitions.hex_58.hex_0d.Def_FlowAllocationGames_UnitRanking_IsUnitRankingProfile
import Definitions.hex_85.hex_e9.Def_FlowAllocationGames_UnitRanking_clearing
import Definitions.hex_ed.hex_d6.Def_FlowAllocationGames_UnitRanking_utility
import Definitions.hex_38.hex_2b.Def_FlowAllocationGames_UnitRanking_deviate

namespace FlowAllocationGames.UnitRanking.ChainAux

lemma deviate_isUnitRanking {n m : ℕ} (Γ : Game n m) (a a' : Profile m)
    (ha : IsUnitRankingProfile Γ a) (ha' : IsUnitRankingProfile Γ a') (C : Finset (Fin n)) :
    IsUnitRankingProfile Γ (deviate Γ a C a') := by
  have key : ∀ v y, ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = v), deviate Γ a C a' e y =
      if v ∈ C then ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = v), a' e y
      else ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = v), a e y := by
    intro v y
    split_ifs with hv
    · refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [deviate, he, hv]
    · refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [deviate, he, hv]
  refine ⟨⟨fun e y => ?_, fun v y => ?_, fun e => ?_⟩, fun v y => ?_⟩
  · unfold deviate; split_ifs
    · exact ha'.1.1 e y
    · exact ha.1.1 e y
  · rw [key]; split_ifs
    · exact ha'.1.2.1 v y
    · exact ha.1.2.1 v y
  · unfold deviate; split_ifs
    · exact ha'.1.2.2 e
    · exact ha.1.2.2 e
  · rw [key]; split_ifs
    · exact ha'.2 v y
    · exact ha.2 v y

/-- For a feasible flow of a unit-ranking profile, the outflow of `v` is `min (c⁺ v) (supply v)`. -/
lemma outFlow_feasible {n m : ℕ} (Γ : Game n m) (a : Profile m) (ha : IsUnitRankingProfile Γ a)
    (f : Fin m → ℕ) (hf : IsFeasible Γ a f) (v : Fin n) :
    outFlow Γ f v = min (cplus Γ v) (supply Γ f v) := by
  rw [← ha.2 v (supply Γ f v)]
  unfold outFlow
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  rw [hf e, he]

lemma exists_in_lt {n m : ℕ} (Γ : Game n m) (f f' : Fin m → ℕ) (v : Fin n)
    (h : supply Γ f v < supply Γ f' v) : ∃ e, Γ.head e = v ∧ f e < f' e := by
  unfold supply inFlow at h
  have h2 : ∑ e ∈ Finset.univ.filter (fun e => Γ.head e = v), f e <
      ∑ e ∈ Finset.univ.filter (fun e => Γ.head e = v), f' e := by omega
  obtain ⟨e, he, hlt⟩ := Finset.exists_lt_of_sum_lt h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact ⟨e, he, hlt⟩

end FlowAllocationGames.UnitRanking.ChainAux

open FlowAllocationGames.UnitRanking FlowAllocationGames.UnitRanking.ChainAux

theorem solution {n m : ℕ} (Γ : Game n m) (a a' : Profile m)
    (ha : IsUnitRankingProfile Γ a) (ha' : IsUnitRankingProfile Γ a') (C : Finset (Fin n))
    (v : Fin n)
    (hv : (v ∈ C ∧ utility Γ a v < utility Γ (deviate Γ a C a') v) ∨
      (v ∉ C ∧ ∃ e, Γ.tail e = v ∧ clearing Γ a e < clearing Γ (deviate Γ a C a') e)) :
    ∃ e, Γ.head e = v ∧ clearing Γ a e < clearing Γ (deviate Γ a C a') e := by
  have hd := deviate_isUnitRanking Γ a a' ha ha' C
  have hf := (clearing_isFeasible_greatest Γ a ha.1).1
  have hf' := (clearing_isFeasible_greatest Γ _ hd.1).1
  apply exists_in_lt
  rcases hv with ⟨_, hlt⟩ | ⟨hvC, e, hte, hlt⟩
  · unfold utility at hlt
    rw [outFlow_feasible Γ a ha _ hf, outFlow_feasible Γ _ hd _ hf'] at hlt
    by_contra hcon
    push_neg at hcon
    have := min_le_min_left (cplus Γ v) hcon
    omega
  · rw [hf e, hf' e] at hlt
    have hdev : deviate Γ a C a' e = a e := by simp [deviate, hte, hvC]
    rw [hdev, hte] at hlt
    by_contra hcon
    push_neg at hcon
    have := ha.1.2.2 e hcon
    omega
