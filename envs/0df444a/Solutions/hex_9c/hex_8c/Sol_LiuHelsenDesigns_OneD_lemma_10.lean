-- Prove2me | solution 1 for LiuHelsenDesigns.OneD.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T08:08:40.673739+00:00
-- url     : https://prove2.me/submissions/df37d75b-cc0a-4834-9b22-88863e391a92

import Definitions.hex_04.hex_e9.Def_LiuHelsenDesigns_OneD_permutations
import Mathlib

set_option autoImplicit false

namespace LiuHelsenDesigns.OneD

theorem lh10_odd_eq_even {I : Type} [Fintype I] [DecidableEq I] (a b : I) (hab : a ≠ b)
    (g : Equiv.Perm I → ℂ) (hgs : ∀ p, g (p * Equiv.swap a b) = g p) :
    ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm I => ¬ Equiv.Perm.sign p = 1), g p =
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm I => Equiv.Perm.sign p = 1), g p := by
  apply Finset.sum_bij (fun p _ => p * Equiv.swap a b)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have h : Equiv.Perm.sign p = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
      · exact absurd h hp
      · exact h
    rw [Equiv.Perm.sign_mul, h, Equiv.Perm.sign_swap hab]; rfl
  · intro p _ q _ h
    exact mul_right_cancel h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨q * Equiv.swap a b, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.Perm.sign_mul, hq, Equiv.Perm.sign_swap hab]; decide
    · simp [mul_assoc]
  · intro p _
    exact (hgs p).symm

theorem lh10_entry {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (hk : k + 2 ≤ Fintype.card I)
    (x y : Fin k → I) :
    (∑ p : Equiv.Perm I, ∏ i, (if x i = p (y i) then (1:ℂ) else 0)) =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm I => Equiv.Perm.sign p = 1),
        ∏ i, (if x i = p (y i) then (1:ℂ) else 0) := by
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : I, a ∉ Set.range y ∧ b ∉ Set.range y ∧ a ≠ b := by
    have h1 : (Finset.univ.image y).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    have h2 : (Finset.univ \ Finset.univ.image y).card
        = Fintype.card I - (Finset.univ.image y).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
    have : 1 < (Finset.univ \ Finset.univ.image y).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
    refine ⟨a, b, ?_, ?_, hab⟩
    · rintro ⟨i, hi⟩; simp at ha; exact ha i hi
    · rintro ⟨i, hi⟩; simp at hb; exact hb i hi
  have hgs : ∀ p : Equiv.Perm I, (∏ i, (if x i = (p * Equiv.swap a b) (y i) then (1:ℂ) else 0))
      = ∏ i, (if x i = p (y i) then (1:ℂ) else 0) := by
    intro p
    apply Finset.prod_congr rfl
    intro i _
    have h1 : y i ≠ a := fun h => ha ⟨i, h⟩
    have h2 : y i ≠ b := fun h => hb ⟨i, h⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Equiv.Perm I => Equiv.Perm.sign p = 1)]
  rw [lh10_odd_eq_even a b hab _ hgs]
  ring

theorem lh10_card {I : Type} [Fintype I] [DecidableEq I] (hI : 2 ≤ Fintype.card I) :
    (Finset.univ : Finset (Equiv.Perm I)).card =
      2 * (Finset.univ.filter (fun p : Equiv.Perm I => Equiv.Perm.sign p = 1)).card := by
  obtain ⟨a, b, hab⟩ : ∃ a b : I, a ≠ b := by
    have : 1 < Fintype.card I := by omega
    exact Fintype.exists_pair_of_one_lt_card this
  have h := lh10_odd_eq_even a b hab (fun _ => (1:ℂ)) (fun _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at h
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Equiv.Perm I)))
    (fun p : Equiv.Perm I => Equiv.Perm.sign p = 1)
  omega

theorem main (ℓ k : ℕ) (hrange : k + 2 ≤ 2 ^ ℓ) :
    permutationAverage (Basis ℓ) k true = permutationAverage (Basis ℓ) k false := by
  have hcard : Fintype.card (Basis ℓ) = 2 ^ ℓ := by simp [Basis]
  have hk : k + 2 ≤ Fintype.card (Basis ℓ) := by rw [hcard]; exact hrange
  let _ : DecidableEq (Basis ℓ) := Classical.decEq _
  ext x y
  have hc := lh10_card (I := Basis ℓ) (by omega)
  have he := lh10_entry (I := Basis ℓ) k hk x y
  unfold permutationAverage finiteAverage permutationSet tensorPower DepthOneQExp.permToMatrix
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.sum_apply, Bool.true_eq_false, false_or,
    Bool.false_eq_true, true_or, Finset.filter_true]
  rw [Finset.card_univ] at hc
  have hc' : ((Finset.univ : Finset (Equiv.Perm (Basis ℓ))).card : ℂ) =
      2 * ((Finset.univ.filter (fun p : Equiv.Perm (Basis ℓ) => Equiv.Perm.sign p = 1)).card : ℂ) := by
    exact_mod_cast hc
  have hne : ((Finset.univ.filter (fun p : Equiv.Perm (Basis ℓ) => Equiv.Perm.sign p = 1)).card : ℂ) ≠ 0 := by
    have : 0 < (Finset.univ.filter (fun p : Equiv.Perm (Basis ℓ) => Equiv.Perm.sign p = 1)).card :=
      Finset.card_pos.mpr ⟨1, by simp⟩
    exact_mod_cast this.ne'
  rw [← Finset.card_univ] at hc
  have e1 := Matrix.sum_apply x y (Finset.univ.filter (fun p : Equiv.Perm (Basis ℓ) => Equiv.Perm.sign p = 1))
    (fun s x y => ∏ i, if x i = s (y i) then (1:ℂ) else 0)
  have e2 := Matrix.sum_apply x y (Finset.univ : Finset (Equiv.Perm (Basis ℓ)))
    (fun s x y => ∏ i, if x i = s (y i) then (1:ℂ) else 0)
  rw [e1, e2, he, hc']
  field_simp

end LiuHelsenDesigns.OneD

theorem solution (ℓ k : ℕ) (hrange : k + 2 ≤ 2 ^ ℓ) :
    LiuHelsenDesigns.OneD.permutationAverage (LiuHelsenDesigns.OneD.Basis ℓ) k true =
      LiuHelsenDesigns.OneD.permutationAverage (LiuHelsenDesigns.OneD.Basis ℓ) k false :=
  LiuHelsenDesigns.OneD.main ℓ k hrange
