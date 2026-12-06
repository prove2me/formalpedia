-- Prove2me | solution 1 for LabelConnected.Treewidth.phi_factorization
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T20:55:38.283234+00:00
-- url     : https://prove2.me/submissions/7d9e81be-4acc-461b-bb83-a6c46e1c0857

import Definitions.hex_0e.hex_df.Def_LabelConnected_Treewidth_Partitions

open Classical

open LabelConnected.Treewidth

namespace LCPhi

variable {U : Type} [Fintype U] [DecidableEq U]

theorem respects_iff (P : UPartition U) (κ : Finset U) :
    Respects P κ ↔ ∀ x y, P.part x = P.part y → (x ∈ κ ↔ y ∈ κ) := by
  constructor
  · intro h x y hxy
    have hb : P.part x ∈ P.parts := P.part_mem.2 (Finset.mem_univ x)
    have hx : x ∈ P.part x := P.mem_part (Finset.mem_univ x)
    have hy : y ∈ P.part x := hxy ▸ P.mem_part (Finset.mem_univ y)
    rcases h _ hb with h1 | h1
    · exact ⟨fun _ => h1 hy, fun _ => h1 hx⟩
    · have h2 := h1 hx; have h3 := h1 hy
      rw [Finset.mem_sdiff] at h2 h3
      exact ⟨fun h => absurd h h2.2, fun h => absurd h h3.2⟩
  · intro h b hb
    by_cases hex : ∃ x ∈ b, x ∈ κ
    · obtain ⟨x, hxb, hxκ⟩ := hex
      left
      intro y hyb
      have : P.part x = P.part y := by
        rw [P.part_eq_of_mem hb hxb, P.part_eq_of_mem hb hyb]
      exact (h x y this).1 hxκ
    · right
      intro y hyb
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ y, fun hy => hex ⟨y, hyb, hy⟩⟩

theorem part_join_iff (π π' : UPartition U) (x y : U) :
    (join π π').part x = (join π π').part y ↔
      Relation.EqvGen (fun x y => π.part x = π.part y ∨ π'.part x = π'.part y) x y := by
  have h1 : y ∈ (join π π').part x ↔ (joinSetoid π π') x y :=
    Finpartition.mem_part_ofSetoid_iff_rel
  have h2 : y ∈ (join π π').part x ↔ (join π π').part y = (join π π').part x :=
    Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ y) (Finset.mem_univ x)
  rw [eq_comm, ← h2, h1]
  rfl

theorem both_iff (π π' : UPartition U) (κ : Finset U) :
    (Respects π κ ∧ Respects π' κ) ↔
      ∀ x y, (join π π').part x = (join π π').part y → (x ∈ κ ↔ y ∈ κ) := by
  rw [respects_iff, respects_iff]
  constructor
  · rintro ⟨h1, h2⟩ x y hxy
    rw [part_join_iff] at hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with h | h
      · exact h1 a b h
      · exact h2 a b h
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    refine ⟨fun x y hxy => h x y ?_, fun x y hxy => h x y ?_⟩
    · rw [part_join_iff]; exact Relation.EqvGen.rel _ _ (Or.inl hxy)
    · rw [part_join_iff]; exact Relation.EqvGen.rel _ _ (Or.inr hxy)

/-- Counting closed cuts of a partition. -/
theorem count_closed (J : UPartition U) (u₀ : U) :
    (Finset.univ.filter fun κ : Cut u₀ =>
        ∀ x y, J.part x = J.part y → (x ∈ κ.1 ↔ y ∈ κ.1)).card = 2 ^ (J.parts.card - 1) := by
  set B0 := J.part u₀ with hB0
  have hB0mem : B0 ∈ J.parts := J.part_mem.2 (Finset.mem_univ u₀)
  have hcardD : ((J.parts.erase B0).powerset).card = 2 ^ (J.parts.card - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem hB0mem]
  rw [← hcardD]
  symm
  refine Finset.card_bij (fun 𝒜 _ => (⟨Finset.univ.filter fun x => J.part x ∈ insert B0 𝒜,
      by simp [hB0]⟩ : Cut u₀)) ?_ ?_ ?_
  · intro 𝒜 _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x y hxy
    rw [hxy]
  · intro 𝒜1 h1 𝒜2 h2 heq
    rw [Finset.mem_powerset] at h1 h2
    have key : ∀ x, J.part x ∈ insert B0 𝒜1 ↔ J.part x ∈ insert B0 𝒜2 := by
      intro x
      have := congrArg (fun κ : Cut u₀ => x ∈ κ.1) heq
      simpa using this
    have sub : ∀ (𝒜 𝒜' : Finset (Finset U)), 𝒜 ⊆ J.parts.erase B0 →
        (∀ x, J.part x ∈ insert B0 𝒜 → J.part x ∈ insert B0 𝒜') → 𝒜 ⊆ 𝒜' := by
      intro 𝒜 𝒜' h k b hb
      have hbP := Finset.mem_of_mem_erase (h hb)
      have hbne := Finset.ne_of_mem_erase (h hb)
      obtain ⟨x, hx⟩ := J.nonempty_of_mem_parts hbP
      have hpx : J.part x = b := J.part_eq_of_mem hbP hx
      have := k x (by rw [hpx]; exact Finset.mem_insert_of_mem hb)
      rw [hpx, Finset.mem_insert] at this
      rcases this with h' | h'
      · exact absurd h' hbne
      · exact h'
    exact Finset.Subset.antisymm (sub _ _ h1 (fun x => (key x).1))
      (sub _ _ h2 (fun x => (key x).2))
  · rintro ⟨κ, hu⟩ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    refine ⟨(J.parts.erase B0).filter fun b => b ⊆ κ, Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
    apply Subtype.ext
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | ⟨⟨_, _⟩, hsub⟩)
      · exact (hκ u₀ x (by rw [h])).1 hu
      · exact hsub (J.mem_part (Finset.mem_univ x))
    · intro hx
      by_cases h : J.part x = B0
      · exact Or.inl h
      · refine Or.inr ⟨⟨h, J.part_mem.2 (Finset.mem_univ x)⟩, ?_⟩
        intro y hy
        have : J.part y = J.part x :=
          (Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ y) (Finset.mem_univ x)).1 hy
        exact (hκ x y this.symm).1 hx

theorem parts_card_pos (J : UPartition U) (u₀ : U) : 1 ≤ J.parts.card :=
  Finset.card_pos.2 ⟨_, J.part_mem.2 (Finset.mem_univ u₀)⟩

theorem parts_eq_univ_iff (J : UPartition U) (u₀ : U) :
    J.parts = {Finset.univ} ↔ J.parts.card = 1 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h
    have hsup := J.sup_parts
    rw [hb, Finset.sup_singleton] at hsup
    rw [hb, show b = Finset.univ from hsup]

end LCPhi

open LCPhi in
theorem solution {U : Type} [Fintype U] [DecidableEq U] (u₀ : U) :
    (∀ π π' : UPartition U,
      (Finset.univ.filter fun κ : Cut u₀ => Respects π κ.1 ∧ Respects π' κ.1).card =
          2 ^ ((join π π').parts.card - 1) ∧
        (Odd (Finset.univ.filter fun κ : Cut u₀ => Respects π κ.1 ∧ Respects π' κ.1).card ↔
          (join π π').parts.card = 1)) ∧
    Phi U = Psi u₀ * (Psi u₀).transpose := by
  have hcount : ∀ π π' : UPartition U,
      (Finset.univ.filter fun κ : Cut u₀ => Respects π κ.1 ∧ Respects π' κ.1).card =
        2 ^ ((join π π').parts.card - 1) := by
    intro π π'
    rw [← count_closed (join π π') u₀]
    congr 1
    ext κ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact both_iff π π' κ.1
  refine ⟨fun π π' => ⟨hcount π π', ?_⟩, ?_⟩
  · rw [hcount]
    have hpos := parts_card_pos (join π π') u₀
    rw [← Nat.not_even_iff_odd, Nat.even_pow]
    constructor
    · intro h
      by_contra hne
      exact h ⟨even_two, by omega⟩
    · intro h ⟨_, h2⟩
      exact h2 (by omega)
  · ext π π'
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Psi, Phi]
    have hsum : (∑ κ : Cut u₀, (if Respects π κ.1 then (1 : ZMod 2) else 0) *
        (if Respects π' κ.1 then 1 else 0)) =
        ((Finset.univ.filter fun κ : Cut u₀ => Respects π κ.1 ∧ Respects π' κ.1).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro κ _
      by_cases h1 : Respects π κ.1 <;> by_cases h2 : Respects π' κ.1 <;> simp [h1, h2]
    rw [hsum, hcount]
    have hpos := parts_card_pos (join π π') u₀
    by_cases h : (join π π').parts.card = 1
    · rw [if_pos ((parts_eq_univ_iff _ u₀).2 h), h]; simp
    · rw [if_neg (fun h' => h ((parts_eq_univ_iff _ u₀).1 h'))]
      obtain ⟨k, hk⟩ : ∃ k, (join π π').parts.card - 1 = k + 1 := ⟨(join π π').parts.card - 2, by omega⟩
      rw [hk, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      have : (2 : ZMod 2) = 0 := rfl
      rw [this, mul_zero]
