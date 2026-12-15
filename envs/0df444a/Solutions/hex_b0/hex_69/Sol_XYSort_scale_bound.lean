-- Prove2me | solution 1 for XYSort.scale_bound
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:40:15.678717+00:00
-- url     : https://prove2.me/submissions/d0652654-0d01-4381-bc81-cdbdc4bc7b8f

import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

open Finset
namespace XYSort
variable {V : Type}

private lemma scale_cut [DecidableEq V] (a : V → ℤ) (k : ℕ) (S : Finset V)
    (h : k < S.card) :
    ∃ L : Finset V, ∃ m : ℤ, L ⊆ S ∧ L.card = k ∧
      (∀ x ∈ L, a x ≤ m) ∧ ∀ x ∈ S \ L, m ≤ a x := by
  induction k generalizing S with
  | zero =>
    obtain ⟨x, _, hx⟩ := S.exists_min_image a (card_pos.mp h)
    exact ⟨∅, a x, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image a (card_pos.mp (by omega))
    obtain ⟨L, m, hL, hc, hl, hr⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hsub := hL.trans (erase_subset x S)
    have hnot : x ∉ L := fun h' => notMem_erase x S (hL h')
    refine ⟨insert x L, max (a x) m, insert_subset hx hsub, by rw [card_insert_of_notMem hnot, hc], ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | h'
      · exact le_max_left _ _
      · exact (hl y h').trans (le_max_right _ _)
    · intro y hy
      simp only [mem_sdiff, mem_insert, not_or] at hy
      exact max_le (hmin y hy.1) (hr y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy.2.1, hy.1⟩, hy.2.2⟩))

private lemma scale_charge (a : V → ℤ) (E : Finset (V × V))
    (hne : ∀ x y, (x,y) ∈ E → a x ≠ a y)
    (huniq : ∀ x y z, (x,y) ∈ E → (x,z) ∈ E →
      Nat.log 2 (a x - a y).natAbs = Nat.log 2 (a x - a z).natAbs → y = z)
    (S : Finset V) (m : ℤ) (C : Finset (V × V)) (hc : ∀ x y, (x,y) ∈ C →
      (x,y) ∈ E ∧ x ∈ S ∧ (a x - m).natAbs ≤ (a x - a y).natAbs ∧
      (a x - a y).natAbs ≤ (a x - m).natAbs * 2) : C.card ≤ S.card * 2 := by
  classical
  let code (p : V × V) := (p.1, Nat.log 2 (a p.1 - a p.2).natAbs - Nat.log 2 (a p.1 - m).natAbs)
  suffices C.card ≤ (S ×ˢ range 2).card by simpa using this
  apply card_le_card_of_injOn code
  · rintro ⟨x,y⟩ h
    obtain ⟨he,hs,_,hu⟩ := hc x y h
    have hne' := hne x y he
    have hu' := Nat.log_mono_right (b := 2) hu
    rw [Nat.log_mul_base (by decide) (by omega)] at hu'
    exact mem_product.mpr ⟨hs, mem_range.mpr (by dsimp [code]; omega)⟩
  · rintro ⟨x,y⟩ hy ⟨x',z⟩ hz h
    simp only [code, Prod.mk.injEq] at h
    obtain ⟨rfl, hh⟩ := h
    obtain ⟨hey,_,hly,_⟩ := hc x y hy
    obtain ⟨hez,_,hlz,_⟩ := hc x z hz
    have := Nat.log_mono_right (b := 2) hly
    have := Nat.log_mono_right (b := 2) hlz
    rw [huniq x y z hey hez (by omega)]
end XYSort
theorem solution {V : Type} [Fintype V] (a : V → ℤ) (E : Finset (V × V))
    (hsym : ∀ x y, (x,y) ∈ E → (y,x) ∈ E)
    (hne : ∀ x y, (x,y) ∈ E → a x ≠ a y)
    (huniq : ∀ x y z, (x,y) ∈ E → (x,z) ∈ E →
      Nat.log 2 (a x - a y).natAbs = Nat.log 2 (a x - a z).natAbs → y = z) :
    E.card ≤ 4 * Fintype.card V * Nat.clog 2 (Fintype.card V) := by
  classical
  let ed (S : Finset V) := E.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)
  have aux (k : ℕ) (S : Finset V) (hk : S.card ≤ 2^k) :
      (ed S).card ≤ 4 * S.card * k := by
    induction k generalizing S with
    | zero =>
      rw [pow_zero] at hk
      have hempty : ed S = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨x,y⟩ h
        obtain ⟨he,hx,hy⟩ := mem_filter.mp h
        exact hne x y he (congrArg a (card_le_one.mp hk x hx y hy))
      simp [hempty]
    | succ k ih =>
      by_cases hsmall : S.card ≤ 2^k
      · exact (ih S hsmall).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      rw [pow_succ] at hk
      obtain ⟨L,m,hsub,hL,hl,hr⟩ := XYSort.scale_cut a (2^k) S (by omega)
      let R := S \ L
      have hR : R.card = S.card - 2^k := by
        unfold R
        rw [card_sdiff_of_subset hsub,hL]
      have hsum : L.card + R.card = S.card := by omega
      have hleft := ih L hL.le
      have hright := ih R (by omega)
      let C := E.filter fun p => p.1 ∈ S ∧ (a p.1 - m).natAbs ≤ (a p.1 - a p.2).natAbs ∧
        (a p.1 - a p.2).natAbs ≤ (a p.1 - m).natAbs * 2
      have hC := XYSort.scale_charge a E hne huniq S m C (fun _ _ h => mem_filter.mp h)
      have hcross (x y : V) (he : (x,y) ∈ E) (hx : x ∈ S) (hy : y ∈ S)
          (hc : a x ≤ m ∧ m ≤ a y ∨ a y ≤ m ∧ m ≤ a x) :
          (x,y) ∈ C ∨ (x,y) ∈ C.image Prod.swap := by
        by_cases hdist : (a y - m).natAbs ≤ (a x - m).natAbs
        · exact Or.inl (mem_filter.mpr ⟨he, hx, by dsimp; omega, by dsimp; omega⟩)
        · exact Or.inr (mem_image.mpr ⟨(y,x),
            mem_filter.mpr ⟨hsym x y he, hy, by dsimp; omega, by dsimp; omega⟩, rfl⟩)
      have hcover : ed S ⊆ (ed L ∪ ed R) ∪ (C ∪ C.image Prod.swap) := by
        rintro ⟨x,y⟩ h
        obtain ⟨he,hx,hy⟩ := mem_filter.mp h
        simp only [mem_union]
        by_cases hxl : x ∈ L
        · by_cases hyl : y ∈ L
          · exact .inl (.inl (mem_filter.mpr ⟨he, hxl, hyl⟩))
          · exact .inr (hcross x y he hx hy (.inl ⟨hl x hxl, hr y (mem_sdiff.mpr ⟨hy,hyl⟩)⟩))
        · have hxr : x ∈ R := mem_sdiff.mpr ⟨hx,hxl⟩
          by_cases hyl : y ∈ L
          · exact .inr (hcross x y he hx hy (.inr ⟨hl y hyl, hr x hxr⟩))
          · exact .inl (.inr (mem_filter.mpr ⟨he,hxr, mem_sdiff.mpr ⟨hy,hyl⟩⟩))
      calc
        _ ≤ _ := card_le_card hcover
        _ ≤ _ := card_union_le _ _
        _ ≤ _ := Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
        _ ≤ (4 * L.card * k + 4 * R.card * k) + (S.card * 2 + S.card * 2) :=
          Nat.add_le_add (Nat.add_le_add hleft hright) (Nat.add_le_add hC (card_image_le.trans hC))
        _ = _ := by rw [← Nat.add_mul, ← Nat.mul_add, hsum, Nat.mul_succ (4 * S.card) k]; omega
  simpa [ed] using aux (Nat.clog 2 (Fintype.card V)) univ (by
    rw [card_univ]
    exact Nat.le_pow_clog (by decide) _)
