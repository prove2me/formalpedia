-- Prove2me | solution 1 for MaxIsoVertexCuts.Shredders.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:47:39.523313+00:00
-- url     : https://prove2.me/submissions/84f79200-c078-4aca-93d4-fa96db40a9d3

import Definitions.hex_38.hex_38.Def_MaxIsoVertexCuts_Shredders_CollectionTargets

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.P33

theorem mem_nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ HypRecov.nbhd G L ↔ v ∉ L ∧ ∃ u ∈ L, G.Adj u v := by
  simp [HypRecov.nbhd]

theorem ind_le (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] (h1 : a ∧ b → c ∧ d) (h2 : a → c ∨ d) (h3 : b → c ∨ d) :
    ((if a then (1:ℝ) else 0) + if b then 1 else 0) ≤ (if c then (1:ℝ) else 0) + if d then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp [ha, hb, hc, hd] at * <;> tauto

theorem weight_eq_sum {n : ℕ} (w : Fin n → ℝ) (X : VSet n) :
    weight w X = ∑ v : Fin n, if v ∈ X then w v else 0 := by
  simp [weight, Finset.sum_ite_mem]

theorem sum_le {n : ℕ} (w : Fin n → ℝ) (hw : Positive w) (A B C D : VSet n)
    (h : ∀ v, ((if v ∈ A then (1:ℝ) else 0) + if v ∈ B then 1 else 0) ≤
      (if v ∈ C then (1:ℝ) else 0) + if v ∈ D then 1 else 0) :
    weight w A + weight w B ≤ weight w C + weight w D := by
  simp only [weight_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have := hw v
  have := h v
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> by_cases hc : v ∈ C <;> by_cases hd : v ∈ D <;>
    simp [ha, hb, hc, hd] at * <;> linarith

theorem pos_of {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : VSet n) (v : Fin n)
    (h : v ∈ HypRecov.nbhd G (X ∩ exterior G Y)) :
    v ∉ Y ∧ (v ∉ X → v ∈ HypRecov.nbhd G X) ∧ (v ∈ X → v ∈ HypRecov.nbhd G Y) := by
  rw [mem_nbhd] at h
  obtain ⟨hv, u, hu, hadj⟩ := h
  simp only [exterior, closedNbhd, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_union, true_and, not_or] at hu hv
  obtain ⟨huX, huY, huN⟩ := hu
  have hvY : v ∉ Y := by
    intro hvY
    apply huN
    rw [mem_nbhd]
    exact ⟨huY, v, hvY, hadj.symm⟩
  refine ⟨hvY, ?_, ?_⟩
  · intro hvX
    rw [mem_nbhd]
    exact ⟨hvX, u, huX, hadj⟩
  · intro hvX
    by_contra hN
    apply hv
    refine ⟨hvX, hvY, hN⟩

theorem part2 {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w) (X Y : VSet n) :
    boundaryWeight G w (X ∩ exterior G Y) + boundaryWeight G w (Y ∩ exterior G X) ≤
      boundaryWeight G w X + boundaryWeight G w Y := by
  unfold boundaryWeight
  apply sum_le w hw
  intro v
  apply ind_le
  · rintro ⟨ha, hb⟩
    have h1 := pos_of G X Y v ha
    have h2 := pos_of G Y X v hb
    exact ⟨h1.2.1 h2.1, h2.2.1 h1.1⟩
  · intro ha
    have h1 := pos_of G X Y v ha
    by_cases hX : v ∈ X
    · exact Or.inr (h1.2.2 hX)
    · exact Or.inl (h1.2.1 hX)
  · intro hb
    have h2 := pos_of G Y X v hb
    by_cases hY : v ∈ Y
    · exact Or.inl (h2.2.2 hY)
    · exact Or.inr (h2.2.1 hY)

theorem part1 {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w) (X Y : VSet n) :
    boundaryWeight G w (X ∩ Y) + boundaryWeight G w (X ∪ Y) ≤
      boundaryWeight G w X + boundaryWeight G w Y := by
  unfold boundaryWeight
  apply sum_le w hw
  intro v
  apply ind_le
  · rintro ⟨ha, hb⟩
    rw [mem_nbhd] at ha hb
    obtain ⟨hv, u, hu, hadj⟩ := ha
    obtain ⟨hv', _⟩ := hb
    simp only [Finset.mem_inter, Finset.mem_union, not_or] at hv hu hv'
    constructor <;> rw [mem_nbhd]
    · exact ⟨hv'.1, u, hu.1, hadj⟩
    · exact ⟨hv'.2, u, hu.2, hadj⟩
  · intro ha
    rw [mem_nbhd] at ha
    obtain ⟨hv, u, hu, hadj⟩ := ha
    simp only [Finset.mem_inter, not_and] at hv hu
    by_cases hX : v ∈ X
    · right; rw [mem_nbhd]; exact ⟨hv hX, u, hu.2, hadj⟩
    · left; rw [mem_nbhd]; exact ⟨hX, u, hu.1, hadj⟩
  · intro hb
    rw [mem_nbhd] at hb
    obtain ⟨hv, u, hu, hadj⟩ := hb
    simp only [Finset.mem_union, not_or] at hv hu
    rcases hu with hu | hu
    · left; rw [mem_nbhd]; exact ⟨hv.1, u, hu, hadj⟩
    · right; rw [mem_nbhd]; exact ⟨hv.2, u, hu, hadj⟩

theorem eq3 {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (X Y : VSet n) :
    boundaryWeight G w (X ∩ exterior G Y) + boundaryWeight G w (Y ∩ exterior G X) =
      boundaryWeight G w (X \ closedNbhd G Y) + boundaryWeight G w (Y \ closedNbhd G X) := by
  have h1 : X ∩ exterior G Y = X \ closedNbhd G Y := by
    ext v; simp [exterior]
  have h2 : Y ∩ exterior G X = Y \ closedNbhd G X := by
    ext v; simp [exterior]
  rw [h1, h2]

end MaxIsoVertexCuts.Shredders.Dev.P33

namespace MaxIsoVertexCuts.Shredders

theorem chk_proposition_3_3 {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (X Y : VSet n) :
    boundaryWeight G w (X ∩ Y) + boundaryWeight G w (X ∪ Y) ≤
      boundaryWeight G w X + boundaryWeight G w Y ∧
    boundaryWeight G w (X ∩ exterior G Y) + boundaryWeight G w (Y ∩ exterior G X) ≤
      boundaryWeight G w X + boundaryWeight G w Y ∧
    boundaryWeight G w (X ∩ exterior G Y) + boundaryWeight G w (Y ∩ exterior G X) =
      boundaryWeight G w (X \ closedNbhd G Y) + boundaryWeight G w (Y \ closedNbhd G X) :=
  ⟨Dev.P33.part1 G w hw X Y, Dev.P33.part2 G w hw X Y, Dev.P33.eq3 G w X Y⟩

end MaxIsoVertexCuts.Shredders
end
end

theorem solution : type_of% @MaxIsoVertexCuts.Shredders.chk_proposition_3_3 := @MaxIsoVertexCuts.Shredders.chk_proposition_3_3
