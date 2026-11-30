-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_9_C
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:07:05.885554+00:00
-- url     : https://prove2.me/submissions/9f359ed3-3d5c-40f4-a227-87b77b4a873e

import Definitions.hex_66.hex_8f.Def_AlmostLinSubsetSum_Main_Basic

set_option autoImplicit false

open AlmostLinSubsetSum.Main

private def translateSet {G : Type*} [Add G] (S : Set G) (a : G) : Set G :=
  (fun x => x + a) '' S

private theorem translateGrowth_add {G : Type*} [AddCommGroup G] (S : Set G)
    (hS : S.Finite) (a b : G) :
    (translateSet S (a + b) \ S).ncard ≤
      (translateSet S a \ S).ncard + (translateSet S b \ S).ncard := by
  have hf (c : G) : (translateSet S c \ S).Finite := (hS.image _).sdiff
  have hsub : translateSet S (a + b) \ S ⊆
      (fun x => x + b) '' (translateSet S a \ S) ∪ (translateSet S b \ S) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
    by_cases h : x + a ∈ S
    · exact Or.inr ⟨⟨x + a, h, add_assoc x a b⟩, hxS⟩
    · exact Or.inl ⟨x + a, ⟨⟨x, hx, rfl⟩, h⟩, add_assoc x a b⟩
  exact (Set.ncard_le_ncard hsub (((hf a).image _).union (hf b))).trans
    ((Set.ncard_union_le _ _).trans_eq (by rw [Set.ncard_image_of_injective _ (add_left_injective b)]))

theorem solution {r : ℕ} (S U : Set (Fin r → ℤ)) (hSfin : S.Finite) (hUfin : U.Finite)
    (hSne : S.Nonempty) (hUne : U.Nonempty) (k : ℕ) (hk : 1 ≤ k)
    (hgrow : 2 * S.ncard ≤ (kFold k U).ncard) :
    ∃ u ∈ U, (S.ncard : ℝ) / (2 * k) ≤ (((fun x => x + u) '' S) \ S).ncard := by
  classical
  by_contra! hsmall
  let T := kFold k U
  have hTfin : T.Finite := by
    let : Fintype U := hUfin.fintype
    convert Set.finite_range (fun f : Fin k → U => ∑ i, (f i).val) using 1
    ext a
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun i => ⟨f i, hf i⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨fun i => (f i).val, fun i => (f i).property, rfl⟩
  have hspos : 0 < S.ncard := (Set.ncard_pos hSfin).2 hSne
  have hTpos : 0 < T.ncard := by dsimp [T]; omega
  have hTne : hTfin.toFinset.Nonempty := by
    rw [← Finset.card_pos, ← Set.ncard_eq_toFinset_card T hTfin]
    exact hTpos
  have lg (a : Fin r → ℤ) (ha : a ∈ T) : ((translateSet S a \ S).ncard : ℝ) < (S.ncard : ℝ) / 2 := by
    obtain ⟨f, hf, rfl⟩ := ha
    have hsum (s : Finset (Fin k)) : ((translateSet S (∑ i ∈ s, f i) \ S).ncard : ℝ) ≤
        ∑ i ∈ s, ((translateSet S (f i) \ S).ncard : ℝ) := by
      induction s using Finset.induction_on with
      | empty => simp [translateSet]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        have h := Nat.cast_le (α := ℝ).mpr (translateGrowth_add S hSfin (f i) (∑ j ∈ s, f j))
        rw [Nat.cast_add] at h
        exact h.trans (add_le_add (le_refl _) ih)
    apply (hsum Finset.univ).trans_lt
    have : NeZero k := ⟨by omega⟩
    calc
      _ < ∑ _i : Fin k, (S.ncard : ℝ) / (2 * k) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        exact fun i _ => hsmall (f i) (hf i)
      _ = _ := by simp [nsmul_eq_mul]; field_simp
  let s := hSfin.toFinset
  let t := hTfin.toFinset
  let overlap (a : Fin r → ℤ) := s.filter (fun x => x + a ∈ S)
  have cover (a : Fin r → ℤ) : ((overlap a).card : ℝ) + (translateSet S a \ S).ncard = S.ncard := by
    have heq : (fun x => x + a) '' ((s.filter (fun x => x + a ∉ S) : Finset _) : Set _) =
        translateSet S a \ S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h : y ∈ S ∧ y + a ∉ S := by simpa [s] using hy
        exact ⟨⟨y, h.1, rfl⟩, h.2⟩
      · rintro ⟨⟨y, hy, rfl⟩, h⟩
        exact ⟨y, by simpa [s, hy, h], rfl⟩
    rw [← heq, Set.ncard_image_of_injective _ (add_left_injective a), Set.ncard_coe_finset]
    rw [Set.ncard_eq_toFinset_card S hSfin]
    simpa [s] using (congrArg (fun n : ℕ => (n : ℝ))
      (Finset.card_filter_add_card_filter_not (s := s) (fun x => x + a ∈ S)))
  have hpair : (t.sigma overlap).card ≤ (s ×ˢ s).card := by
    refine Finset.card_le_card_of_injOn (fun (p : Σ _ : Fin r → ℤ, Fin r → ℤ) =>
      (p.2, p.2 + p.1)) ?_ ?_
    · rintro ⟨a, x⟩ hx
      have hx' : x ∈ s ∧ x + a ∈ S := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2)
      exact Finset.mem_product.mpr ⟨hx'.1, by simpa [s] using hx'.2⟩
    · rintro ⟨a, x⟩ _ ⟨b, y⟩ _ hab
      obtain ⟨rfl, hab⟩ := Prod.mk.inj hab
      obtain rfl := add_left_cancel hab
      rfl
  have hlarge : (t.card : ℝ) * ((S.ncard : ℝ) / 2) < ∑ a ∈ t, ((overlap a).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_lt_sum_of_nonempty hTne
    intro a ha
    have := lg a (by simpa [t] using ha)
    linarith [cover a]
  rw [Finset.card_sigma, Finset.card_product] at hpair
  have hpairR : (∑ a ∈ t, ((overlap a).card : ℝ)) ≤ (S.ncard : ℝ) * S.ncard := by
    norm_cast
    simpa [Set.ncard_eq_toFinset_card S hSfin, s] using hpair
  have htR : 2 * (S.ncard : ℝ) ≤ t.card := by
    change 2 * (S.ncard : ℝ) ≤ (hTfin.toFinset.card : ℝ)
    rw [← Set.ncard_eq_toFinset_card T hTfin]
    exact_mod_cast hgrow
  have hle := mul_le_mul_of_nonneg_right htR (by positivity : 0 ≤ (S.ncard : ℝ) / 2)
  nlinarith
