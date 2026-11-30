-- Prove2me | solution 1 for ErdosRubinTaylor.bad_lists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:20:02.746978+00:00
-- url     : https://prove2.me/submissions/69c9a3bf-005c-4b74-aa7b-c9e7b8659b09

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Theorems.hex_26.hex_63.Thm_ErdosRubinTaylor_gallai_mono
public import Theorems.hex_07.hex_9f.Thm_ErdosRubinTaylor_three_le_of_not_clique
public import Theorems.hex_39.hex_3f.Thm_ErdosRubinTaylor_cut_decomp
public import Theorems.hex_54.hex_5a.Thm_ErdosRubinTaylor_dIn_split
public import Theorems.hex_0a.hex_52.Thm_ErdosRubinTaylor_dIn_cycle
public import Theorems.hex_9c.hex_98.Thm_ErdosRubinTaylor_not_two_col_cycle
public import Theorems.hex_99.hex_8b.Thm_ErdosRubinTaylor_connected_iff_sconn
public import Theorems.hex_04.hex_4f.Thm_ErdosRubinTaylor_dIn_le_ncard
public import Theorems.hex_bf.hex_36.Thm_ErdosRubinTaylor_ncard_eq_filter


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution (G : SimpleGraph V) : ∀ n, ∀ T : Set V, T.ncard = n → SConn G T →
    Gallai G T →
    ∃ L : V → Finset ℕ, (∀ v ∈ T, dIn G T v ≤ (L v).card) ∧ ¬ ColIn G T L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hTn hT hG
  classical
  by_cases hK : IsCliqueOn G T
  · refine ⟨fun _ => range (T.ncard - 1), fun v hv => by simpa using dIn_le_ncard G T hv, ?_⟩
    rintro ⟨f, hf1, hf2⟩
    obtain ⟨t, ht⟩ := hT.1
    have := card_le_card_of_injOn f (s := univ.filter (· ∈ T)) (t := range (T.ncard - 1))
      (fun v hv => Finset.mem_coe.2 (hf1 v (by simpa using hv))) (by
        intro u hu v hv huv
        by_contra hne
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        exact hf2 u hu v hv (hK u hu v hv hne) huv)
    rw [← ncard_eq_filter, card_range] at this
    have : 0 < T.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨t, ht⟩
    omega
  by_cases h2c : ∀ x ∈ T, SConn G (T \ {x})
  · have h3 := three_le_of_not_clique hT hK
    rcases hG T le_rfl h3 (fun x hx => connected_iff_sconn.2 (h2c x hx)) with h | ⟨m, hm, ⟨e⟩⟩
    · exact absurd h hK
    · refine ⟨fun _ => {0, 1}, fun v hv => ?_, ?_⟩
      · rw [dIn_cycle e hm (by omega) hv]; simp
      · rintro ⟨f, hf1, hf2⟩
        exact not_two_col_cycle e hm (by omega) f hf1 hf2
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
  have hlt1 : (insert x A).ncard < n := by
    rw [← hTn]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    rw [Set.ssubset_iff_of_subset hT1]
    obtain ⟨b, hb⟩ := hBne
    refine ⟨b, (hBT hb).1, ?_⟩
    rintro (h | h)
    · exact (hBT hb).2 h
    · exact Set.disjoint_left.1 hdisj h hb
  have hlt2 : (insert x B).ncard < n := by
    rw [← hTn]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    rw [Set.ssubset_iff_of_subset hT2]
    obtain ⟨a, ha⟩ := hAne
    refine ⟨a, (hAT ha).1, ?_⟩
    rintro (h | h)
    · exact (hAT ha).2 h
    · exact Set.disjoint_left.1 hdisj ha h
  obtain ⟨L1, hL1, hbad1⟩ := ih _ hlt1 _ rfl hA (gallai_mono hG hT1)
  obtain ⟨L2, hL2, hbad2⟩ := ih _ hlt2 _ rfl hB (gallai_mono hG hT2)
  have hinj1 : Function.Injective (fun c : ℕ => 2 * c) := fun a b h => by simp at h; omega
  have hinj2 : Function.Injective (fun c : ℕ => 2 * c + 1) := fun a b h => by simp at h; omega
  refine ⟨fun v => if v = x then (L1 x).image (2 * ·) ∪ (L2 x).image (2 * · + 1)
    else if v ∈ A then (L1 v).image (2 * ·) else (L2 v).image (2 * · + 1), ?_, ?_⟩
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      simp only [ite_true]
      rw [card_union_of_disjoint, card_image_of_injective _ hinj1,
        card_image_of_injective _ hinj2, hdx]
      · have := hL1 v (Set.mem_insert _ _); have := hL2 v (Set.mem_insert _ _); omega
      · rw [Finset.disjoint_left]
        intro c h1 h2
        obtain ⟨a, -, rfl⟩ := mem_image.1 h1
        obtain ⟨b, -, hb⟩ := mem_image.1 h2
        omega
    · simp only [hvx, ite_false]
      by_cases hvA : v ∈ A
      · simp only [hvA, ite_true]
        rw [card_image_of_injective _ hinj1, hdA v hvA]
        exact hL1 v (Set.mem_insert_of_mem _ hvA)
      · have hvB : v ∈ B := by
          have : v ∈ A ∪ B := hAB ▸ ⟨hv, hvx⟩
          exact this.resolve_left hvA
        simp only [hvA, ite_false]
        rw [card_image_of_injective _ hinj2, hdB v hvB]
        exact hL2 v (Set.mem_insert_of_mem _ hvB)
  · rintro ⟨f, hf1, hf2⟩
    have hf1x := hf1 x hx
    simp only [ite_true] at hf1x
    rcases mem_union.1 hf1x with h | h
    · apply hbad1
      have hev : ∀ u ∈ insert x A, ∃ c ∈ L1 u, f u = 2 * c := by
        intro u hu
        rcases hu with rfl | hu
        · obtain ⟨c, hc, he⟩ := mem_image.1 h; exact ⟨c, hc, he.symm⟩
        · have hux : u ≠ x := fun h' => (hAT hu).2 h'
          have := hf1 u (hAT hu).1
          simp only [hux, hu, ite_false, ite_true] at this
          obtain ⟨c, hc, he⟩ := mem_image.1 this
          exact ⟨c, hc, he.symm⟩
      refine ⟨fun v => f v / 2, fun v hv => ?_, fun u hu v hv huv => ?_⟩
      · obtain ⟨c, hc, he⟩ := hev v hv
        have : f v / 2 = c := by omega
        simpa [this] using hc
      · obtain ⟨c, hc, he⟩ := hev u hu
        obtain ⟨d, hd, hd'⟩ := hev v hv
        have := hf2 u (hT1 hu) v (hT1 hv) huv
        simp only
        omega
    · apply hbad2
      have hod : ∀ u ∈ insert x B, ∃ c ∈ L2 u, f u = 2 * c + 1 := by
        intro u hu
        rcases hu with rfl | hu
        · obtain ⟨c, hc, he⟩ := mem_image.1 h; exact ⟨c, hc, he.symm⟩
        · have hux : u ≠ x := fun h' => (hBT hu).2 h'
          have huA : u ∉ A := fun h' => Set.disjoint_left.1 hdisj h' hu
          have := hf1 u (hBT hu).1
          simp only [hux, huA, ite_false] at this
          obtain ⟨c, hc, he⟩ := mem_image.1 this
          exact ⟨c, hc, he.symm⟩
      refine ⟨fun v => f v / 2, fun v hv => ?_, fun u hu v hv huv => ?_⟩
      · obtain ⟨c, hc, he⟩ := hod v hv
        have : f v / 2 = c := by omega
        simpa [this] using hc
      · obtain ⟨c, hc, he⟩ := hod u hu
        obtain ⟨d, hd, hd'⟩ := hod v hv
        have := hf2 u (hT2 hu) v (hT2 hv) huv
        simp only
        omega
end ErdosRubinTaylor
