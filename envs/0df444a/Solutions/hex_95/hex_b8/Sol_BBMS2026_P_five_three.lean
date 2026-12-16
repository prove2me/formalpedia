-- Prove2me | solution 1 for BBMS2026.P_five_three
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T23:20:06.839654+00:00
-- url     : https://prove2.me/submissions/e8ab3351-9d78-47a5-a00d-d4ed9cfae954

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

set_option autoImplicit false

namespace BBMS2026

open Finset

-- Reused from our accepted BBMS2026 archive proofs (~/prove2me-proofs/2026-12-16_bbms-chebyshev-permutation-arrays).
theorem P_le_of {n d M : ℕ}
    (hM : ∀ A : Finset (Equiv.Perm (Fin n)), IsChebArray d A → A.card ≤ M) : P n d ≤ M := by
  apply csSup_le
  · exact ⟨0, ∅, fun σ hσ => by simp at hσ, rfl⟩
  · rintro k ⟨A, hA, rfl⟩
    exact hM A hA

theorem le_P_of {n d M : ℕ}
    (hM : ∀ A : Finset (Equiv.Perm (Fin n)), IsChebArray d A → A.card ≤ M)
    (A : Finset (Equiv.Perm (Fin n))) (hA : IsChebArray d A) : A.card ≤ P n d := by
  apply le_csSup
  · refine ⟨M, ?_⟩
    rintro k ⟨B, hB, rfl⟩
    exact hM B hB
  · exact ⟨A, hA, rfl⟩

theorem P_eq_of {n d M : ℕ}
    (hM : ∀ A : Finset (Equiv.Perm (Fin n)), IsChebArray d A → A.card ≤ M)
    (A : Finset (Equiv.Perm (Fin n))) (hA : IsChebArray d A) (hcard : A.card = M) :
    P n d = M :=
  le_antisymm (P_le_of hM) (hcard ▸ le_P_of hM A hA)

theorem exists_far {n d : ℕ} (hd : 0 < d) (σ τ : Equiv.Perm (Fin n))
    (h : d ≤ chebDist σ τ) : ∃ x, d ≤ Nat.dist (σ x : ℕ) (τ x : ℕ) := by
  unfold chebDist at h
  obtain ⟨x, -, hx⟩ := (Finset.le_sup_iff (by simpa using hd)).1 h
  exact ⟨x, hx⟩

theorem card_filter_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x => p (σ x)).card = (Finset.univ.filter p).card := by
  rw [← Finset.card_map σ.toEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨σ.symm y, by simpa using hy, by simp⟩

/-- A permutation from an explicit bijective table. -/
def pm {n : ℕ} (f g : Fin n → Fin n) (h₁ : Function.LeftInverse g f)
    (h₂ : Function.RightInverse g f) : Equiv.Perm (Fin n) :=
  ⟨f, g, h₁, h₂⟩

/-- In an array with distance `m + 1` on `m + 2` symbols, any two distinct rows have a column
where one row is `m + 1` and the other is `0`. -/
theorem far_pair (m : ℕ) (σ τ : Equiv.Perm (Fin (m + 2))) (h : m + 1 ≤ chebDist σ τ) :
    σ.symm (Fin.last (m + 1)) = τ.symm 0 ∨ τ.symm (Fin.last (m + 1)) = σ.symm 0 := by
  obtain ⟨x, hx⟩ := exists_far (Nat.succ_pos m) σ τ h
  have h1 := (σ x).isLt
  have h2 := (τ x).isLt
  have hd : m + 1 ≤ (σ x : ℕ) - (τ x : ℕ) + ((τ x : ℕ) - (σ x : ℕ)) := hx
  rcases Nat.lt_or_ge (σ x : ℕ) (τ x : ℕ) with hlt | hge
  · right
    have hs' : (σ x : ℕ) = 0 := by omega
    have ht' : (τ x : ℕ) = m + 1 := by omega
    have hs : σ x = 0 := Fin.ext (by simp [hs'])
    have ht : τ x = Fin.last (m + 1) := Fin.ext (by simp [ht'])
    rw [(Equiv.symm_apply_eq _).2 ht.symm, (Equiv.symm_apply_eq _).2 hs.symm]
  · left
    have hs' : (σ x : ℕ) = m + 1 := by omega
    have ht' : (τ x : ℕ) = 0 := by omega
    have hs : σ x = Fin.last (m + 1) := Fin.ext (by simp [hs'])
    have ht : τ x = 0 := Fin.ext (by simp [ht'])
    rw [(Equiv.symm_apply_eq _).2 hs.symm, (Equiv.symm_apply_eq _).2 ht.symm]

/-- `P(n, n - 1) ≤ 3`: an array with distance `m + 1` on `m + 2` symbols has at most 3 rows. -/
theorem card_le_three (m : ℕ) (A : Finset (Equiv.Perm (Fin (m + 2))))
    (hA : IsChebArray (m + 1) A) : A.card ≤ 3 := by
  have hab : ∀ σ : Equiv.Perm (Fin (m + 2)), σ.symm (Fin.last (m + 1)) ≠ σ.symm 0 := by
    intro σ h
    have := σ.symm.injective h
    exact absurd (congrArg Fin.val this) (by simp)
  set E := (A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ p.1.symm (Fin.last (m + 1)) = p.2.symm 0 with hE
  have hEinj : Set.InjOn Prod.fst
      (↑E : Set (Equiv.Perm (Fin (m + 2)) × Equiv.Perm (Fin (m + 2)))) := by
    rintro ⟨σ, τ⟩ hp ⟨σ', τ'⟩ hq (hst : σ = σ')
    subst hst
    rw [Finset.mem_coe, hE, Finset.mem_filter, Finset.mem_product] at hp hq
    obtain ⟨⟨-, hτ⟩, -, hpe⟩ := hp
    obtain ⟨⟨-, hτ'⟩, -, hqe⟩ := hq
    have h0 : τ.symm 0 = τ'.symm 0 := hpe.symm.trans hqe
    by_contra hne
    have hne' : τ ≠ τ' := fun h => hne (by rw [h])
    rcases far_pair m τ τ' (hA τ hτ τ' hτ' hne') with h | h
    · exact hab τ (h.trans h0.symm)
    · exact hab τ' (h.trans h0)
  have hE_le : E.card ≤ A.card := by
    have := Finset.card_le_card_of_injOn Prod.fst (fun p hp =>
      (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1) hEinj
    exact this
  have hsub : A.offDiag ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨σ, τ⟩ hp
    rw [Finset.mem_offDiag] at hp
    obtain ⟨hσ, hτ, hne⟩ := hp
    rcases far_pair m σ τ (hA σ hσ τ hτ hne) with h | h
    · exact Finset.mem_union_left _ (by simp [hE, hσ, hτ, hne, h])
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(τ, σ), ?_, rfl⟩)
      simp [hE, hσ, hτ, Ne.symm hne, h]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le E (E.image Prod.swap)
  have h3 : (E.image Prod.swap).card ≤ E.card := Finset.card_image_le
  rw [Finset.offDiag_card] at h1
  have hk : A.card * A.card ≤ 3 * A.card := by
    have : A.card ≤ A.card * A.card := Nat.le_mul_self _
    omega
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · omega
  · exact Nat.le_of_mul_le_mul_right hk hpos

/-- `P(5, 3) ≤ 10`: the set of positions holding `3` and `4` determines the row. -/
theorem card_le_ten (A : Finset (Equiv.Perm (Fin 5))) (hA : IsChebArray 3 A) : A.card ≤ 10 := by
  let H : Equiv.Perm (Fin 5) → Finset (Fin 5) := fun σ => Finset.univ.filter fun x => 3 ≤ (σ x : ℕ)
  have hmaps : ∀ σ ∈ A, H σ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)) := by
    intro σ _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    simp only [H]
    rw [card_filter_perm σ (fun y : Fin 5 => 3 ≤ (y : ℕ))]
    decide
  have hinj : Set.InjOn H A := by
    intro σ hσ τ hτ hHst
    by_contra hne
    obtain ⟨x, hx⟩ := exists_far (by norm_num) σ τ (hA σ hσ τ hτ hne)
    have hmem : x ∈ H σ ↔ x ∈ H τ := by rw [hHst]
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have h1 := (σ x).isLt
    have h2 := (τ x).isLt
    unfold Nat.dist at hx
    by_cases hs : 3 ≤ (σ x : ℕ)
    · have ht := hmem.1 hs
      omega
    · have ht : ¬ 3 ≤ (τ x : ℕ) := fun h => hs (hmem.2 h)
      omega
  have := Finset.card_le_card_of_injOn H hmaps hinj
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
  exact this.trans (by decide)

def rows43 : Finset (Equiv.Perm (Fin 4)) :=
  {pm ![0, 1, 2, 3] ![0, 1, 2, 3] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![1, 2, 3, 0] ![3, 0, 1, 2] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![3, 1, 0, 2] ![2, 1, 3, 0] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)}

def rows54 : Finset (Equiv.Perm (Fin 5)) :=
  {pm ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![4, 1, 2, 0, 3] ![3, 1, 2, 4, 0] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)}

def rows53 : Finset (Equiv.Perm (Fin 5)) :=
  {pm ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![0, 2, 3, 4, 1] ![0, 4, 1, 2, 3] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![1, 2, 4, 0, 3] ![3, 0, 1, 4, 2] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![1, 4, 0, 3, 2] ![2, 0, 4, 3, 1] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![2, 3, 1, 0, 4] ![3, 2, 0, 1, 4] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![2, 4, 3, 1, 0] ![4, 3, 0, 2, 1] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![3, 0, 1, 4, 2] ![1, 2, 4, 0, 3] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![3, 1, 4, 2, 0] ![4, 1, 3, 0, 2] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![4, 0, 2, 1, 3] ![1, 3, 2, 4, 0] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
   pm ![4, 3, 0, 2, 1] ![2, 4, 3, 1, 0] (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)}

set_option maxRecDepth 100000 in
theorem P_four_three_arch : P 4 3 = 3 :=
  P_eq_of (card_le_three 2) rows43 (by unfold IsChebArray; decide) (by decide)

set_option maxRecDepth 100000 in
theorem P_five_four_arch : P 5 4 = 3 :=
  P_eq_of (card_le_three 3) rows54 (by unfold IsChebArray; decide) (by decide)

set_option maxRecDepth 100000 in
theorem P_five_three_arch : P 5 3 = 10 :=
  P_eq_of card_le_ten rows53 (by unfold IsChebArray; decide) (by decide)

end BBMS2026

theorem solution : BBMS2026.P 5 3 = 10 := BBMS2026.P_five_three_arch
