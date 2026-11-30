-- Prove2me | solution 1 for ErdosRubinTaylor.regular_gallai_block
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:31.450526+00:00
-- url     : https://prove2.me/submissions/869cd4b1-6528-46c2-84fc-a82b9dc70151

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Theorems.hex_26.hex_63.Thm_ErdosRubinTaylor_gallai_mono
public import Theorems.hex_07.hex_9f.Thm_ErdosRubinTaylor_three_le_of_not_clique
public import Theorems.hex_eb.hex_c0.Thm_ErdosRubinTaylor_two_le_ncard_insert
public import Theorems.hex_0f.hex_94.Thm_ErdosRubinTaylor_adj_of_sconn_insert
public import Theorems.hex_39.hex_3f.Thm_ErdosRubinTaylor_cut_decomp
public import Theorems.hex_54.hex_5a.Thm_ErdosRubinTaylor_dIn_split
public import Theorems.hex_ed.hex_c9.Thm_ErdosRubinTaylor_block_regular
public import Theorems.hex_99.hex_8b.Thm_ErdosRubinTaylor_connected_iff_sconn
public import Theorems.hex_2e.hex_90.Thm_ErdosRubinTaylor_dIn_eq


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution (G : SimpleGraph V) (k : ℕ) : ∀ n, ∀ T : Set V, ∀ y : V,
    T.ncard = n → SConn G T → Gallai G T → (∀ v ∈ T, dIn G T v ≤ k) →
    (∀ v ∈ T, v ≠ y → dIn G T v = k) →
    IsCliqueOn G T ∨ ∃ m, Odd m ∧ Nonempty (G.induce T ≃g cycleGraph m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T y hTn hT hG hle hreg
  by_cases hK : IsCliqueOn G T
  · exact Or.inl hK
  by_cases h2c : ∀ x ∈ T, SConn G (T \ {x})
  · exact hG T le_rfl (three_le_of_not_clique hT hK)
      (fun x hx => connected_iff_sconn.2 (h2c x hx))
  exfalso
  push Not at h2c
  obtain ⟨x, hx, hcut⟩ := h2c
  have hne : (T \ {x}).Nonempty := by
    by_contra hemp
    apply hK
    intro a ha b hb hab
    exfalso
    apply hemp
    by_cases hax : a = x
    · exact ⟨b, hb, fun h => hab (hax.trans (Set.mem_singleton_iff.1 h).symm)⟩
    · exact ⟨a, ha, hax⟩
  obtain ⟨A, B, hAB, hdisj, hAne, hBne, hnoadj, hA, hB⟩ := cut_decomp hT hx hcut hne
  obtain ⟨hdA, hdB, hdx⟩ := dIn_split hAB hdisj hx hnoadj
  have hAT : A ⊆ T \ {x} := hAB ▸ Set.subset_union_left
  have hBT : B ⊆ T \ {x} := hAB ▸ Set.subset_union_right
  have hT1 : insert x A ⊆ T := Set.insert_subset hx (hAT.trans Set.sdiff_subset)
  have hT2 : insert x B ⊆ T := Set.insert_subset hx (hBT.trans Set.sdiff_subset)
  have hxA : x ∉ A := fun h => (hAT h).2 rfl
  have hxB : x ∉ B := fun h => (hBT h).2 rfl
  obtain ⟨a0, ha0, hxa0⟩ := adj_of_sconn_insert hA hAne hxA
  obtain ⟨b0, hb0, hxb0⟩ := adj_of_sconn_insert hB hBne hxB
  have hpos1 : 0 < dIn G (insert x A) x := by
    classical
    rw [dIn_eq]; exact card_pos.2 ⟨a0, by simp [ha0, hxa0]⟩
  have hpos2 : 0 < dIn G (insert x B) x := by
    classical
    rw [dIn_eq]; exact card_pos.2 ⟨b0, by simp [hb0, hxb0]⟩
  have hxk := hle x hx
  by_cases hyA : y ∈ A
  · have hlt2 : (insert x B).ncard < n := by
      rw [← hTn]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      rw [Set.ssubset_iff_of_subset hT2]
      refine ⟨a0, (hAT ha0).1, ?_⟩
      rintro (h | h)
      · exact (hAT ha0).2 h
      · exact Set.disjoint_left.1 hdisj ha0 h
    have hblk := ih _ hlt2 (insert x B) x rfl hB (gallai_mono hG hT2) (by
      intro v hv
      rcases hv with rfl | hv
      · omega
      · rw [← hdB v hv]; exact hle v (hBT hv).1) (by
      intro v hv hvx
      rcases hv with rfl | hv
      · exact absurd rfl hvx
      · rw [← hdB v hv]
        exact hreg v (hBT hv).1 (fun h => Set.disjoint_left.1 hdisj (by rw [h]; exact hyA) hv))
    have := block_regular hblk (two_le_ncard_insert hb0 (G.ne_of_adj hxb0))
      (Set.mem_insert x B) (Set.mem_insert_of_mem x hb0)
    rw [← hdB b0 hb0, hreg b0 (hBT hb0).1
      (fun h => Set.disjoint_left.1 hdisj (by rw [h]; exact hyA) hb0)] at this
    omega
  · have hlt1 : (insert x A).ncard < n := by
      rw [← hTn]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      rw [Set.ssubset_iff_of_subset hT1]
      refine ⟨b0, (hBT hb0).1, ?_⟩
      rintro (h | h)
      · exact (hBT hb0).2 h
      · exact Set.disjoint_left.1 hdisj h hb0
    have hblk := ih _ hlt1 (insert x A) x rfl hA (gallai_mono hG hT1) (by
      intro v hv
      rcases hv with rfl | hv
      · omega
      · rw [← hdA v hv]; exact hle v (hAT hv).1) (by
      intro v hv hvx
      rcases hv with rfl | hv
      · exact absurd rfl hvx
      · rw [← hdA v hv]
        exact hreg v (hAT hv).1 (fun h => hyA (by rw [← h]; exact hv)))
    have := block_regular hblk (two_le_ncard_insert ha0 (G.ne_of_adj hxa0))
      (Set.mem_insert x A) (Set.mem_insert_of_mem x ha0)
    rw [← hdA a0 ha0, hreg a0 (hAT ha0).1 (fun h => hyA (by rw [← h]; exact ha0))] at this
    omega
end ErdosRubinTaylor
