-- Prove2me | solution 1 for EFXCounterex.Submodular.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:03:37.426156+00:00
-- url     : https://prove2.me/submissions/9a0ed6e9-947f-4d89-9f67-7fd901ed868c

import Mathlib
import Definitions.hex_19.hex_29.Def_LittleCharity_EFX_Setting
import Definitions.hex_ca.hex_32.Def_EFXCounterex_Submodular_Setting
import Definitions.hex_4e.hex_a2.Def_EFXCounterex_Submodular_Instance

open EFXCounterex.Submodular

private def lemma31UNat (i : Fin 3) (S : Finset (Fin 8)) : ℕ :=
  if S.card = 0 then 0
  else if S.card = 1 then 1
  else S.offDiag.sup fun p => pairVal i (kind p.1) (kind p.2)

private lemma lemma31_u_eq_cast (i : Fin 3) (S : Finset (Fin 8)) :
    u i S = (lemma31UNat i S : ℝ) := by
  unfold u lemma31UNat
  split_ifs <;> norm_num

private def lemma31Goods (P Q : Fin 3) (r : Fin 8) : Finset (Fin 8) :=
  typeGoods P ∪ typeGoods Q ∪ {r, gx}

private def lemma31Witness (P Q R : Fin 3) (W : Finset (Fin 8)) : Prop :=
  3 ≤ W.card ∧
    ((gx ∈ W ∧ ∃ p ∈ W, kind p = .typ P) ∨
      (∃ q ∈ W, ∃ r' ∈ W, kind q = .typ Q ∧ kind r' = .typ R))

private instance (P Q R : Fin 3) (W : Finset (Fin 8)) :
    Decidable (lemma31Witness P Q R W) := by
  unfold lemma31Witness
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem lemma31_finite :
    ∀ P Q R : Fin 3, P ≠ Q → P ≠ R → Q ≠ R →
    ∀ r : Fin 8, kind r = .typ R →
    ∀ i j : Fin 3, i ≠ j →
    ∀ Y : Finset (Fin 8), Y ⊆ lemma31Goods P Q r →
      2 ≤ Y.card → 2 ≤ (lemma31Goods P Q r \ Y).card →
      (∀ g ∈ lemma31Goods P Q r \ Y,
        lemma31UNat i ((lemma31Goods P Q r \ Y).erase g) ≤ lemma31UNat i Y) →
      (∀ g ∈ Y,
        lemma31UNat j (Y.erase g) ≤ lemma31UNat j (lemma31Goods P Q r \ Y)) →
      lemma31Witness P Q R Y ∨ lemma31Witness P Q R (lemma31Goods P Q r \ Y) := by
  decide +kernel

theorem solution (P Q R : Fin 3) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (r : Fin 8) (hr : kind r = .typ R)
    (i j : Fin 3) (hij : i ≠ j) (Y Z : Finset (Fin 8))
    (hdisj : Disjoint Y Z) (hunion : Y ∪ Z = typeGoods P ∪ typeGoods Q ∪ {r, gx})
    (hY : 2 ≤ Y.card) (hZ : 2 ≤ Z.card)
    (hi : ∀ g ∈ Z, u i (Z.erase g) ≤ u i Y)
    (hj : ∀ g ∈ Y, u j (Y.erase g) ≤ u j Z) :
    ∃ W ∈ ({Y, Z} : Finset (Finset (Fin 8))), 3 ≤ W.card ∧
      ((gx ∈ W ∧ ∃ p ∈ W, kind p = .typ P) ∨
        (∃ q ∈ W, ∃ r' ∈ W, kind q = .typ Q ∧ kind r' = .typ R)) := by
  have hUnion : Y ∪ Z = lemma31Goods P Q r := hunion
  have hsub : Y ⊆ lemma31Goods P Q r := by
    intro g hg
    rw [← hUnion]
    exact Finset.mem_union_left Z hg
  have hZeq : Z = lemma31Goods P Q r \ Y := by
    ext g
    constructor
    · intro hz
      apply Finset.mem_sdiff.mpr
      constructor
      · rw [← hUnion]
        exact Finset.mem_union_right Y hz
      · intro hy
        exact Finset.disjoint_left.mp hdisj hy hz
    · intro hg
      obtain ⟨hG, hnY⟩ := Finset.mem_sdiff.mp hg
      rw [← hUnion] at hG
      rcases Finset.mem_union.mp hG with hy | hz
      · exact False.elim (hnY hy)
      · exact hz
  subst Z
  have hiNat : ∀ g ∈ lemma31Goods P Q r \ Y,
      lemma31UNat i ((lemma31Goods P Q r \ Y).erase g) ≤ lemma31UNat i Y := by
    intro g hg
    have h := hi g hg
    rw [lemma31_u_eq_cast, lemma31_u_eq_cast] at h
    exact_mod_cast h
  have hjNat : ∀ g ∈ Y,
      lemma31UNat j (Y.erase g) ≤ lemma31UNat j (lemma31Goods P Q r \ Y) := by
    intro g hg
    have h := hj g hg
    rw [lemma31_u_eq_cast, lemma31_u_eq_cast] at h
    exact_mod_cast h
  rcases lemma31_finite P Q R hPQ hPR hQR r hr i j hij Y hsub hY hZ hiNat hjNat with h | h
  · exact ⟨Y, by simp, h⟩
  · exact ⟨lemma31Goods P Q r \ Y, by simp, h⟩
