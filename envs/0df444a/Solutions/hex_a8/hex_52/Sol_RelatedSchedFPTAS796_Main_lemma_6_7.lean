-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_6_7
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:45:31.205126+00:00
-- url     : https://prove2.me/submissions/32daf0a9-bd6a-455d-9e65-4b95501f36d2

import Definitions.hex_11.hex_28.Def_RelatedSchedFPTAS796_Main_Lattice
import Theorems.hex_64.hex_83.Thm_Erdos338Proof_kneser_nsmul

set_option autoImplicit false


open RelatedSchedFPTAS796.Main
open scoped Pointwise BigOperators

private theorem sumset_in_subgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : AddSubgroup G) (B : Finset G) (hB : ∀ b ∈ B, b ∈ T) (m : ℕ) :
    ∀ b ∈ m • B, b ∈ T := by
  induction m with
  | zero => simpa using T.zero_mem
  | succ m ih =>
    intro b hb
    rw [succ_nsmul] at hb
    obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.mp hb
    exact T.add_mem (ih _ ha) (hB _ hc)

private theorem sumset_has_majority {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    (T : AddSubgroup G) (B : Finset G) (hB : ∀ b ∈ B, b ∈ T) (h0 : 0 ∈ B)
    (m : ℕ) (hsize : Nat.card T ≤ m * B.card)
    (hgen : ∀ H : AddSubgroup G, H < T → ∃ b ∈ B, b ∉ H) :
    Nat.card T < 2 * (m • B).card := by
  have hm : 1 ≤ m := by
    by_contra! h
    have ht := Nat.card_pos (α := T)
    have : m = 0 := by omega
    simp [this] at hsize
    omega
  let F := m • B
  let J := F.addStab
  let H := symG (F : Set G)
  have hf0 : 0 ∈ F := Finset.zero_mem_nsmul h0
  have hF : F.Nonempty := ⟨0, hf0⟩
  have hJ : (J : Set G) = (H : Set G) := Finset.coe_addStab hF
  have hFsub : ∀ b ∈ F, b ∈ T := sumset_in_subgroup T B hB m
  have hHsub : H ≤ T := by
    intro g hg
    have hg' : g ∈ J := by rw [← Finset.mem_coe, hJ]; exact hg
    have hh := (Finset.mem_addStab' hF).mp hg' hf0
    exact hFsub g (by simpa using hh)
  have hcJ : 0 < J.card := Finset.card_pos.mpr hF.addStab
  by_cases hEq : H = T
  · have hall (g : T) : (g : G) ∈ F := by
      have hg : (g : G) ∈ H := hEq.symm ▸ g.property
      have hg' : (g : G) ∈ J := by rw [← Finset.mem_coe, hJ]; exact hg
      simpa using (Finset.mem_addStab' hF).mp hg' hf0
    have hle : Nat.card T ≤ F.card := by
      rw [← Fintype.card_coe F, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective (fun g : T => (⟨g.val, hall g⟩ : F))
        (fun a b h => Subtype.ext (congrArg (fun x : F => (x : G)) h))
    have ht := Nat.card_pos (α := T)
    change Nat.card T < 2 * F.card
    omega
  obtain ⟨b, hb, hbH⟩ := hgen H (lt_of_le_of_ne hHsub hEq)
  have hs₁ : B.card ≤ (B + J).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_add.mpr ⟨x, hx, 0, hF.zero_mem_addStab, add_zero x⟩
  have hs₂ : 2 * J.card ≤ (B + J).card := by
    let trans := J.map (Equiv.addLeft b).toEmbedding
    have hd : Disjoint J trans := by
      rw [Finset.disjoint_left]
      intro a ha hat
      obtain ⟨g, hg, hga⟩ := Finset.mem_map.mp hat
      change b + g = a at hga
      have hha : a ∈ H := by change a ∈ (H : Set G); rw [← hJ]; exact ha
      have hhg : g ∈ H := by change g ∈ (H : Set G); rw [← hJ]; exact hg
      apply hbH
      have := H.sub_mem hha hhg
      rwa [← hga, add_sub_cancel_right] at this
    have hu : J ∪ trans ⊆ B + J := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_add.mpr ⟨0, h0, x, hx, zero_add x⟩
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_add.mpr ⟨b, hb, g, hg, rfl⟩
    have hcard := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint hd, Finset.card_map] at hcard
    omega
  have hk := Erdos338Proof.kneser_nsmul hm B ⟨0, h0⟩
  change m * (B + J).card ≤ F.card + (m - 1) * J.card at hk
  have ha := hsize.trans ((Nat.mul_le_mul_left m hs₁).trans hk)
  have hb := (Nat.mul_le_mul_left m hs₂).trans hk
  have hid : (m - 1) * J.card + J.card = m * J.card := by
    calc
      _ = (m - 1 + 1) * J.card := by ring
      _ = _ := by rw [Nat.sub_add_cancel hm]
  have hmul : m * (2 * J.card) = 2 * (m * J.card) := by ring
  rw [hmul] at hb
  change Nat.card T < 2 * F.card
  omega

private theorem sumset_covers_of_majority {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    (T : AddSubgroup G) (F : Finset G) (hF : ∀ b ∈ F, b ∈ T)
    (h : Nat.card T < 2 * F.card) : (T : Set G) ⊆ (F + F : Finset G) := by
  classical
  intro x hx
  change x ∈ F + F
  by_contra hnot
  let tr := F.map (⟨fun y => x - y, fun _ _ he => (sub_right_inj).mp he⟩ : G ↪ G)
  have hdis : Disjoint F tr := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hb
    change x - b = a at hab
    exact hnot (Finset.mem_add.mpr ⟨a, ha, b, hb, by rw [← hab, sub_add_cancel]⟩)
  have hmem (y : G) (hy : y ∈ F ∪ tr) : y ∈ T := by
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hF y hy
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact T.sub_mem hx (hF b hb)
  have hcard := Nat.card_le_card_of_injective
    (fun y : ↥(F ∪ tr) => (⟨y.val, hmem y y.property⟩ : T))
    (fun a b h => Subtype.ext (congrArg (fun x : T => (x : G)) h))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_union_of_disjoint hdis, Finset.card_map] at hcard
  omega


theorem solution {d : ℕ} (Z Λ : AddSubgroup (Fin d → ℤ)) (hZ : Z.FiniteIndex)
    (hΛ : Λ.FiniteIndex) (hΛZ : Λ ≤ Z) (A : Set (Fin d → ℤ)) (hAZ : A ⊆ Z) (k : ℕ)
    (h1 : (0 : (Fin d → ℤ) ⧸ Λ) ∈ modL Λ A)
    (h2 : (Λ.index : ℚ) / Z.index ≤ ((k / 2 : ℕ) : ℚ) * Nat.card (modL Λ A))
    (h3 : ∀ Λ' : AddSubgroup (Fin d → ℤ), Λ' < Z → 2 ≤ (modL Λ' A).encard) :
    modL Λ (k • A) = modL Λ (Z : Set (Fin d → ℤ)) := by
  classical
  let _ : Λ.FiniteIndex := hΛ
  let _ : Z.FiniteIndex := hZ
  let q := QuotientAddGroup.mk' Λ
  let T := Z.map q
  let B := (modL Λ A).toFinite.toFinset
  let m := k / 2
  have hBc : (B : Set ((Fin d → ℤ) ⧸ Λ)) = modL Λ A := Set.Finite.coe_toFinset _
  have h0 : 0 ∈ B := by rwa [← Finset.mem_coe, hBc]
  have hB (b : (Fin d → ℤ) ⧸ Λ) (hb : b ∈ B) : b ∈ T := by
    rw [← Finset.mem_coe, hBc] at hb
    obtain ⟨v, hv, rfl⟩ := hb
    exact AddSubgroup.mem_map.mpr ⟨v, hAZ hv, rfl⟩
  have hTc : (T : Set ((Fin d → ℤ) ⧸ Λ)) = modL Λ (Z : Set (Fin d → ℤ)) := rfl
  have cardT : Nat.card T = Λ.relIndex Z := by
    rw [← AddSubgroup.relIndex_ker Z q, QuotientAddGroup.ker_mk']
  have hsize : Nat.card T ≤ m * B.card := by
    have hidx := AddSubgroup.relIndex_mul_index hΛZ
    have hz : 0 < (Z.index : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hZ.index_ne_zero
    have he : (Λ.index : ℚ) / Z.index = (Λ.relIndex Z : ℚ) := by
      apply (div_eq_iff hz.ne').mpr
      exact_mod_cast hidx.symm
    have hcardB : Nat.card ↥(modL Λ A) = B.card := by
      rw [← hBc]
      change Nat.card ↥B = _
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [he, hcardB] at h2
    rw [cardT]
    exact_mod_cast h2
  have hgen (H : AddSubgroup ((Fin d → ℤ) ⧸ Λ)) (hH : H < T) : ∃ b ∈ B, b ∉ H := by
    by_contra! h
    let S := H.comap q
    have hZS : T.comap q = Z := by
      rw [AddSubgroup.comap_map_eq, QuotientAddGroup.ker_mk', sup_eq_left.mpr hΛZ]
    have hSZ : S < Z := by
      rw [← hZS]
      exact (AddSubgroup.comap_lt_comap_of_surjective (QuotientAddGroup.mk'_surjective Λ)).2 hH
    have hAS : A ⊆ S := by
      intro a ha
      apply h (q a)
      rw [← Finset.mem_coe, hBc]
      exact ⟨a, ha, rfl⟩
    have small : modL S A ⊆ {(0 : (Fin d → ℤ) ⧸ S)} := by
      rintro _ ⟨v, hv, rfl⟩
      exact Set.mem_singleton_iff.mpr ((QuotientAddGroup.eq_zero_iff v).mpr (hAS hv))
    have hc := Set.encard_mono small
    rw [Set.encard_singleton] at hc
    exact (not_le_of_gt (by decide : (1 : ℕ∞) < 2)) ((h3 S hSZ).trans hc)
  have hmaj := sumset_has_majority T B hB h0 m hsize hgen
  have hcover := sumset_covers_of_majority T (m • B) (sumset_in_subgroup T B hB m) hmaj
  have hmap : modL Λ (k • A) = (↑(k • B) : Set ((Fin d → ℤ) ⧸ Λ)) := by
    change q '' (k • A) = _
    rw [Set.image_nsmul q, Finset.coe_nsmul, hBc]
    rfl
  rw [hmap, ← hTc]
  apply Set.Subset.antisymm
  · exact sumset_in_subgroup T B hB k
  · intro x hx
    have hsum := hcover hx
    have hkk : m + m ≤ k := by dsimp [m]; omega
    rw [← add_nsmul] at hsum
    exact Finset.nsmul_subset_nsmul_right h0 hkk hsum


