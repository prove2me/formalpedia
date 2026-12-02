-- Prove2me | solution 1 for Erdos20.erdos_20
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T19:24:05.25541+00:00
-- url     : https://prove2.me/submissions/cd251777-36dd-422d-832f-b2d0d51c7bf3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_79.hex_5a.Def_Erdos20_defs
import Theorems.hex_94.hex_25.Thm_OAI_Combinatorics_Sunflower_erdosRadoSunflower
import Mathlib.Data.Set.Card

open Erdos20
open scoped Classical

namespace Q551

theorem small_mem (n k : ℕ) (hk : k ≤ 2) {α : Type} (F : Set (Set α))
    (h : (∀ A ∈ F, A.ncard = n) ∧ 2 ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  obtain ⟨_, h2⟩ := h
  have hfin : F.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨S, hS, hc⟩ := Set.exists_subset_card_eq (s := F) (n := k) (by omega)
  refine ⟨S, hS, hc, ?_⟩
  have hSf : S.Finite := hfin.subset hS
  interval_cases k
  · rw [(Set.ncard_eq_zero hSf).1 hc]; exact isSunflower_empty
  · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.1 hc; exact isSunflower_singleton a
  · obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.1 hc
    refine ⟨x ∩ y, ?_⟩
    intro A hA B hB hAB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · rfl
    · exact Set.inter_comm _ _
    · exact absurd rfl hAB

theorem big_mem (C n k : ℕ) (hC1 : 1 ≤ C) (hn : 0 < n)
    (hC : ∀ (n : ℕ) (α : Type) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = n) → C ^ n < F.card →
      ∃ G ⊆ F, G.card = k ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K)
    {α : Type} (F : Set (Set α))
    (h : (∀ A ∈ F, A.ncard = n) ∧ C ^ n + 1 ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  classical
  obtain ⟨hF, hcard⟩ := h
  have hpos : 1 ≤ C ^ n := Nat.one_le_pow _ _ hC1
  have hfin : F.Finite := Set.finite_of_ncard_pos (by omega)
  have hA : ∀ A ∈ F, A.Finite := fun A hAF =>
    Set.finite_of_ncard_pos (by rw [hF A hAF]; exact hn)
  let g : Set α → Finset α := fun A => if h : A.Finite then h.toFinset else ∅
  have hg : ∀ A ∈ F, (↑(g A) : Set α) = A := by
    intro A hAF
    simp only [g, dif_pos (hA A hAF)]
    exact (hA A hAF).coe_toFinset
  have hginj : Set.InjOn g F := fun A hAF B hBF h => by
    rw [← hg A hAF, ← hg B hBF, h]
  let F' : Finset (Finset α) := hfin.toFinset.image g
  have hF'card : F'.card = F.ncard := by
    rw [Set.ncard_eq_toFinset_card F hfin]
    exact Finset.card_image_of_injOn (by simpa using hginj)
  have hF'k : ∀ A ∈ F', A.card = n := by
    intro A hAF'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hAF'
    have hBF : B ∈ F := by simpa using hB
    have := hF B hBF
    rw [← hg B hBF, Set.ncard_coe_finset] at this
    exact this
  obtain ⟨G, hGF, hGc, K, hK⟩ := hC n α F' hF'k (by omega)
  refine ⟨F ∩ g ⁻¹' (↑G : Set (Finset α)), Set.inter_subset_left, ?_, ⟨(↑K : Set α), ?_⟩⟩
  · have himg : g '' (F ∩ g ⁻¹' (↑G : Set (Finset α))) = (↑G : Set (Finset α)) := by
      ext x
      constructor
      · rintro ⟨A, ⟨_, hAG⟩, rfl⟩
        exact hAG
      · intro hx
        have hx' : x ∈ F' := hGF hx
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hx'
        exact ⟨B, ⟨by simpa using hB, hx⟩, rfl⟩
    rw [← (hginj.mono Set.inter_subset_left).ncard_image, himg,
      Set.ncard_coe_finset, hGc]
  · intro A hA B hB hAB
    have := hK (g A) hA.2 (g B) hB.2 (fun h => hAB (hginj hA.1 hB.1 h))
    rw [← hg A hA.1, ← hg B hB.1, ← Finset.coe_inter, this]

theorem pow_gap (C n : ℕ) (hC1 : 1 ≤ C) (hn : 0 < n) : C ^ n + 1 < (C + 2) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, pow_succ]
  have h1 : C ^ m ≤ (C + 2) ^ m := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ C ^ m := Nat.one_le_pow _ _ hC1
  nlinarith [Nat.mul_le_mul_right (C + 2) h1]

end Q551

open Q551 in
theorem solution : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → Erdos20.f n k < (c k) ^ n := by
  have key : ∀ k, ∃ c : ℕ, ∀ n, 0 < n → Erdos20.f n k < c ^ n := by
    intro k
    by_cases hk : 3 ≤ k
    · obtain ⟨C, hC1, hC⟩ := OAI.Combinatorics.Sunflower.erdosRadoSunflower.{0} k hk
      refine ⟨C + 2, fun n hn => ?_⟩
      have hmem : C ^ n + 1 ∈ {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
          ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S} :=
        fun {α} F h => big_mem C n k hC1 hn (fun n α F h1 h2 => hC n α F h1 h2) F h
      exact lt_of_le_of_lt (Nat.sInf_le hmem) (pow_gap C n hC1 hn)
    · refine ⟨3, fun n hn => ?_⟩
      have hmem : 2 ∈ {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
          ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S} :=
        fun {α} F h => small_mem n k (by omega) F h
      have : 2 < 3 ^ n := by
        calc 2 < 3 := by norm_num
          _ = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact lt_of_le_of_lt (Nat.sInf_le hmem) this
  choose c hc using key
  exact ⟨c, fun n k hn => hc k n hn⟩
