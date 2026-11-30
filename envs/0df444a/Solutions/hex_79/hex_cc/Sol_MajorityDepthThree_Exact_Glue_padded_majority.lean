-- Prove2me | solution 1 for MajorityDepthThree.Exact.Glue.padded_majority
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:27.885541+00:00
-- url     : https://prove2.me/submissions/ad0aa880-c096-467b-a918-968f79cf061b

import Definitions.hex_b4.hex_cd.Def_MajorityDepthThree_Exact_Circuits

set_option autoImplicit false

namespace MajorityDepthThree.Exact.CIRCPad

open MajorityDepthThree.Exact

def circB (n : ℕ) (b : Fin (n / 4)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x.val / 4 = b.val)

def circU (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => 4 * (n / 4) ≤ x.val ∧ x.val < 4 * (n / 4) + (n % 4 + 1) / 2)

theorem mem_circB {n : ℕ} (b : Fin (n / 4)) (x : Fin n) : x ∈ circB n b ↔ x.val / 4 = b.val := by
  simp [circB]

theorem mem_circU {n : ℕ} (x : Fin n) :
    x ∈ circU n ↔ 4 * (n / 4) ≤ x.val ∧ x.val < 4 * (n / 4) + (n % 4 + 1) / 2 := by
  simp [circU]

theorem fin_filter_card (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : Fin n => P x.val)).card = ((Finset.range n).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1⟩, h2, rfl⟩

theorem card_circB {n : ℕ} (b : Fin (n / 4)) : (circB n b).card = 4 := by
  unfold circB
  rw [fin_filter_card n (fun y => y / 4 = b.val)]
  have hb := b.2
  have : (Finset.range n).filter (fun y => y / 4 = b.val) = Finset.Ico (4 * b.val) (4 * b.val + 4) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem card_circU (n : ℕ) : (circU n).card = (n % 4 + 1) / 2 := by
  unfold circU
  rw [fin_filter_card n (fun y => 4 * (n / 4) ≤ y ∧ y < 4 * (n / 4) + (n % 4 + 1) / 2)]
  have : (Finset.range n).filter (fun y => 4 * (n / 4) ≤ y ∧ y < 4 * (n / 4) + (n % 4 + 1) / 2) =
      Finset.Ico (4 * (n / 4)) (4 * (n / 4) + (n % 4 + 1) / 2) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem circB_disj {n : ℕ} (b b' : Fin (n / 4)) (h : b ≠ b') : Disjoint (circB n b) (circB n b') := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_circB] at h1 h2
  exact h (Fin.ext (by omega))

theorem circU_disj {n : ℕ} (b : Fin (n / 4)) : Disjoint (circU n) (circB n b) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_circU] at h1; rw [mem_circB] at h2
  have := b.2
  omega

theorem mem_padded {n : ℕ} (c : Clause (Fin n)) :
    c ∈ paddedMajorityCNF n ↔ c.2 = ∅ ∧
      ((c.1.card = 3 ∧ ∃ b < n / 4, ∀ x ∈ c.1, x.val / 4 = b) ∨
        ∃ x : Fin n, c.1 = {x} ∧ 4 * (n / 4) ≤ x.val ∧ x.val < 4 * (n / 4) + (n % 4 + 1) / 2) := by
  unfold paddedMajorityCNF
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem pad_mem_T {n : ℕ} (S : Finset (Fin n)) :
    S ∈ transversals Finset.univ (paddedMajorityCNF n) ↔
      (∀ b, 2 ≤ (S ∩ circB n b).card) ∧ circU n ⊆ S := by
  have hT : S ∈ transversals Finset.univ (paddedMajorityCNF n) ↔
      ∀ c ∈ paddedMajorityCNF n, c.Holds S := by
    simp [transversals]
  rw [hT]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro b
      by_contra hlt
      push Not at hlt
      have hsd := Finset.card_sdiff_add_card_inter (circB n b) S
      rw [card_circB, Finset.inter_comm] at hsd
      obtain ⟨c, hc, hcc⟩ := Finset.exists_subset_card_eq (s := circB n b \ S) (n := 3) (by omega)
      have hmem : (c, (∅ : Finset (Fin n))) ∈ paddedMajorityCNF n := by
        rw [mem_padded]
        refine ⟨rfl, Or.inl ⟨hcc, b.val, b.2, fun x hx => ?_⟩⟩
        exact (mem_circB b x).mp (Finset.mem_sdiff.mp (hc hx)).1
      rcases h _ hmem with h1 | h1
      · obtain ⟨x, hx⟩ := h1
        rw [Finset.mem_inter] at hx
        exact (Finset.mem_sdiff.mp (hc hx.2)).2 hx.1
      · obtain ⟨x, hx⟩ := h1; simp at hx
    · intro x hx
      have hmem : (({x} : Finset (Fin n)), (∅ : Finset (Fin n))) ∈ paddedMajorityCNF n := by
        rw [mem_padded]
        exact ⟨rfl, Or.inr ⟨x, rfl, (mem_circU x).mp hx⟩⟩
      rcases h _ hmem with h1 | h1
      · obtain ⟨y, hy⟩ := h1
        simp only [Finset.mem_inter, Finset.mem_singleton] at hy
        rw [← hy.2]; exact hy.1
      · obtain ⟨y, hy⟩ := h1; simp at hy
  · rintro ⟨hB, hU⟩ c hc
    rw [mem_padded] at hc
    obtain ⟨h2, h⟩ := hc
    left
    rcases h with ⟨h3, b0, hb0, hall⟩ | ⟨x, hx, hxU⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      set b : Fin (n / 4) := ⟨b0, hb0⟩
      have hsub : c.1 ⊆ circB n b := fun x hx => (mem_circB b x).mpr (hall x hx)
      have hsub2 : S ∩ circB n b ⊆ circB n b \ c.1 := by
        intro x hx
        rw [Finset.mem_inter] at hx
        refine Finset.mem_sdiff.mpr ⟨hx.2, fun hxc => ?_⟩
        have : x ∈ S ∩ c.1 := Finset.mem_inter.mpr ⟨hx.1, hxc⟩
        rw [hne] at this; simp at this
      have h1 := Finset.card_le_card hsub2
      rw [Finset.card_sdiff_of_subset hsub, card_circB, h3] at h1
      have := hB b
      omega
    · refine ⟨x, ?_⟩
      rw [hx, Finset.mem_inter, Finset.mem_singleton]
      exact ⟨hU ((mem_circU x).mpr hxU), rfl⟩

/-- The decomposition set `D(S)`. -/
theorem card_D {n : ℕ} (f : Fin (n / 4) → Finset (Fin n)) (hf : ∀ b, f b ⊆ circB n b) :
    (circU n ∪ Finset.univ.biUnion f).card = (n % 4 + 1) / 2 + ∑ b, (f b).card := by
  rw [Finset.card_union_of_disjoint, card_circU, Finset.card_biUnion]
  · intro b _ b' _ hbb'
    exact Finset.disjoint_of_subset_left (hf b) (Finset.disjoint_of_subset_right (hf b') (circB_disj b b' hbb'))
  · rw [Finset.disjoint_biUnion_right]
    intro b _
    exact Finset.disjoint_of_subset_right (hf b) (circU_disj b)

theorem inter_D {n : ℕ} (f : Fin (n / 4) → Finset (Fin n)) (hf : ∀ b, f b ⊆ circB n b)
    (b : Fin (n / 4)) : (circU n ∪ Finset.univ.biUnion f) ∩ circB n b = f b := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx | ⟨b', hb'⟩, hxB⟩
    · exact absurd hxB (Finset.disjoint_left.mp (circU_disj b) hx)
    · by_cases hbb : b' = b
      · rw [← hbb]; exact hb'
      · exact absurd hxB (Finset.disjoint_left.mp (circB_disj b' b hbb) (hf b' hb'))
  · intro hx
    exact ⟨Or.inr ⟨b, hx⟩, hf b hx⟩

theorem D_sub {n : ℕ} (S : Finset (Fin n)) (hU : circU n ⊆ S) :
    circU n ∪ Finset.univ.biUnion (fun b => S ∩ circB n b) ⊆ S := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter] at hx
  rcases hx with hx | ⟨b, hx, -⟩
  · exact hU hx
  · exact hx

theorem sum_two {m : ℕ} (a : Fin m → ℕ) (h2 : ∀ b, 2 ≤ a b) (hs : ∑ b, a b ≤ 2 * m) :
    ∀ b, a b = 2 := by
  have hsplit : ∑ b, a b = ∑ b, (a b - 2) + ∑ _b : Fin m, 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => by have := h2 b; omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsplit
  have hz : ∑ b, (a b - 2) = 0 := by omega
  intro b
  have := (Finset.sum_eq_zero_iff.mp hz) b (Finset.mem_univ _)
  have := h2 b
  omega

end MajorityDepthThree.Exact.CIRCPad

open MajorityDepthThree.Exact MajorityDepthThree.Exact.CIRCPad

theorem solution (n : ℕ) :
    ValidCNF (Finset.univ : Finset (Fin n)) (paddedMajorityCNF n) ∧
    Width 3 (paddedMajorityCNF n) ∧ Monotone (paddedMajorityCNF n) ∧
    Threshold Finset.univ (paddedMajorityCNF n) (majorityThreshold n) ∧
    theta Finset.univ (paddedMajorityCNF n) (majorityThreshold n) = 6 ^ (n / 4) := by
  have hu : majorityThreshold n = (n % 4 + 1) / 2 + 2 * (n / 4) := by
    unfold majorityThreshold; omega
  -- lower bound on the size of a transversal
  have hlow : ∀ S ∈ transversals Finset.univ (paddedMajorityCNF n),
      (n % 4 + 1) / 2 + ∑ b, (S ∩ circB n b).card ≤ S.card := by
    intro S hS
    rw [pad_mem_T] at hS
    rw [← card_D (fun b => S ∩ circB n b) (fun b => Finset.inter_subset_right)]
    exact Finset.card_le_card (D_sub S hS.2)
  have hsum : ∀ S ∈ transversals Finset.univ (paddedMajorityCNF n),
      2 * (n / 4) ≤ ∑ b, (S ∩ circB n b).card := by
    intro S hS
    rw [pad_mem_T] at hS
    calc 2 * (n / 4) = ∑ _b : Fin (n / 4), 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun b _ => hS.1 b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [mem_padded] at hc
    refine ⟨Finset.subset_univ _, Finset.subset_univ _, ?_⟩
    rw [hc.1]; exact Finset.disjoint_empty_right _
  · intro c hc
    rw [mem_padded] at hc
    unfold Clause.width
    rw [hc.1, Finset.card_empty]
    rcases hc.2 with ⟨h3, -⟩ | ⟨x, hx, -⟩
    · omega
    · rw [hx, Finset.card_singleton]; omega
  · intro c hc
    exact ((mem_padded c).mp hc).1
  · intro S hS
    have := hlow S hS
    have := hsum S hS
    omega
  · unfold theta
    rw [Finset.card_nbij' (fun S => fun b => S ∩ circB n b)
      (fun f => circU n ∪ Finset.univ.biUnion f)
      (t := Fintype.piFinset (fun b => Finset.powersetCard 2 (circB n b)))]
    · rw [Fintype.card_piFinset]
      simp only [Finset.card_powersetCard, card_circB]
      simp [show Nat.choose 4 2 = 6 by rfl]
    · intro S hS
      rw [Finset.mem_coe, layer, Finset.mem_filter] at hS
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      have h1 := hlow S hS.1
      have h2 := sum_two (fun b => (S ∩ circB n b).card)
        (fun b => ((pad_mem_T S).mp hS.1).1 b) (by omega)
      intro b
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.inter_subset_right, h2 b⟩
    · intro f hf
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hf
      have hf' : ∀ b, f b ⊆ circB n b := fun b => (Finset.mem_powersetCard.mp (hf b)).1
      have hf2 : ∀ b, (f b).card = 2 := fun b => (Finset.mem_powersetCard.mp (hf b)).2
      rw [Finset.mem_coe, layer, Finset.mem_filter, pad_mem_T, card_D f hf']
      refine ⟨⟨fun b => ?_, Finset.subset_union_left⟩, ?_⟩
      · rw [inter_D f hf' b, hf2 b]
      · simp only [hf2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hu]; ring
    · intro S hS
      rw [Finset.mem_coe, layer, Finset.mem_filter] at hS
      have hTS := (pad_mem_T S).mp hS.1
      apply Finset.eq_of_subset_of_card_le (D_sub S hTS.2)
      rw [card_D (fun b => S ∩ circB n b) (fun b => Finset.inter_subset_right)]
      have h1 := hlow S hS.1
      have h2 := sum_two (fun b => (S ∩ circB n b).card) (fun b => hTS.1 b) (by omega)
      simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    · intro f hf
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hf
      have hf' : ∀ b, f b ⊆ circB n b := fun b => (Finset.mem_powersetCard.mp (hf b)).1
      funext b
      exact inter_D f hf' b
