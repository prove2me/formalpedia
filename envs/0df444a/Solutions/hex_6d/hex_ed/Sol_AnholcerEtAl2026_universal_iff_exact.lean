-- Prove2me | solution 1 for AnholcerEtAl2026.universal_iff_exact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:33:08.569461+00:00
-- url     : https://prove2.me/submissions/8fe494c6-4f70-4337-8b4e-dcb63298e360

import Theorems.hex_17.hex_7c.Thm_AnholcerEtAl2026_exact_defect
import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs

namespace AnholcerEtAl2026
open Finset

private theorem powersetCard_sub_one {α : Type*} [DecidableEq α] {s t : Finset α}
    (hs : s.Nonempty) : t ∈ s.powersetCard (s.card - min 1 s.card) ↔ ∃ x ∈ s, t = s.erase x := by
  have hpos := hs.card_pos
  rw [min_eq_left (by omega), mem_powersetCard]
  constructor
  · rintro ⟨hsub, hcard⟩
    have hdiff : (s \ t).card = 1 := by
      rw [card_sdiff_of_subset hsub, hcard]
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    have hx' : x ∈ s \ t := by simp [hx]
    refine ⟨x, (mem_sdiff.mp hx').1, ?_⟩
    ext y
    rw [mem_erase]
    constructor
    · intro hy
      exact ⟨fun h => (mem_sdiff.mp hx').2 (h ▸ hy), hsub hy⟩
    · rintro ⟨hne, hy⟩
      by_contra ht
      have hys : y ∈ s \ t := mem_sdiff.mpr ⟨hy, ht⟩
      rw [hx, mem_singleton] at hys
      exact hne hys
  · rintro ⟨x, hx, rfl⟩
    exact ⟨erase_subset _ _, card_erase_of_mem hx⟩

private theorem arc_iff_defect {n : ℕ} (w : List (Fin n))
    (σ : Fin n → Equiv.Perm (Fin w.length)) (i j : Fin n) :
    EFXArc w σ i j ↔ efhxDefect w σ 1 i j ≤ 0 := by
  classical
  let s := bundle σ (turnFn w) j
  let t := bundle σ (turnFn w) i
  by_cases hs : s.Nonempty
  · unfold EFXArc efhxDefect
    change (∀ g ∈ s, worth σ i (s \ {g}) ≤ worth σ i t) ↔ _
    rw [sub_nonpos, sup'_le_iff]
    constructor
    · intro h u hu
      obtain ⟨g, hg, rfl⟩ := (powersetCard_sub_one hs).mp hu
      rw [← sdiff_singleton_eq_erase]
      exact_mod_cast h g hg
    · intro h g hg
      have hmem := (powersetCard_sub_one hs).mpr ⟨g, hg, rfl⟩
      rw [sdiff_singleton_eq_erase]
      exact_mod_cast h _ hmem
  · have hempty : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    change (∀ g ∈ s, worth σ i (s \ {g}) ≤ worth σ i t) ↔ _
    unfold efhxDefect
    change _ ↔ (s.powersetCard (s.card - min 1 s.card)).sup' _ _ - (worth σ i t : ℤ) ≤ 0
    rw [sub_nonpos, sup'_le_iff]
    have hpos : 0 ≤ (worth σ i t : ℤ) := Int.natCast_nonneg _
    simpa [hempty, worth] using hpos

private theorem maxDefect_nonpos_iff {n : ℕ} (w : List (Fin n)) (i j : Fin n) :
    maxDefect w 1 i j ≤ 0 ↔ ∀ σ, EFXArc w σ i j := by
  simp only [maxDefect, sup'_le_iff, mem_univ, true_implies, arc_iff_defect]

private theorem lastTurns_one {n : ℕ} (w : List (Fin n)) (j : Fin n) (h : (turnsOf w j).Nonempty) :
    lastTurns w 1 j = {(turnsOf w j).max' h} := by
  ext t
  simp only [lastTurns, mem_filter, mem_singleton, Nat.lt_one_iff, card_eq_zero]
  constructor
  · rintro ⟨ht, hlast⟩
    apply le_antisymm (le_max' _ _ ht)
    by_contra! ht'
    have hm : (turnsOf w j).max' h ∈ (turnsOf w j).filter (t < ·) :=
      mem_filter.mpr ⟨max'_mem _ _, ht'⟩
    rw [hlast] at hm
    exact notMem_empty _ hm
  · rintro rfl
    refine ⟨max'_mem _ _, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_filter.mp hx).2.not_ge (le_max' _ _ (mem_filter.mp hx).1)

private theorem universal_iff_of_exact
    (hexact : ∀ {n : ℕ} (w : List (Fin n)) (i j : Fin n), i ≠ j → (turnsOf w j).Nonempty → ∀ h : ℕ,
      maxDefect w h i j = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) + Lam w h i j)
    {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)) :
    Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
      (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX) := by
  have hdef (i j : Fin n) (hij : G.Adj i j) (hx : (turnsOf w j).Nonempty) :
      maxDefect w 1 i j ≤ 0 ↔
        (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hx) := by
    rw [hexact w i j hij.ne hx 1, lastTurns_one w j hx, sum_singleton]
    omega
  constructor
  · intro h i j hij hx
    exact (hdef i j hij hx).mp ((maxDefect_nonpos_iff w i j).mpr fun σ => h σ i j hij)
  · intro h σ i j hij
    by_cases hx : (turnsOf w j).Nonempty
    · exact (maxDefect_nonpos_iff w i j).mp ((hdef i j hij hx).mpr (h i j hij hx)) σ
    · have hempty : turnsOf w j = ∅ := not_nonempty_iff_eq_empty.mp hx
      unfold EFXArc bundle turnFn
      change ∀ g ∈ (turnsOf w j).image (taken σ (turnFn w)), _
      rw [hempty, image_empty]
      simp

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

theorem _root_.solution {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)) :
    Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
      (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX) := by
  exact universal_iff_of_exact AnholcerEtAl2026.exact_defect G w

end AnholcerEtAl2026
