-- Prove2me | solution 1 for CatalyticNC2.exists_balanced_system
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:39:17.799364+00:00
-- url     : https://prove2.me/submissions/ce41601c-f925-4114-9ba7-0f27925068c1

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Theorems.hex_43.hex_04.Thm_CatalyticNC2_balanced_order
open CatalyticNC2

namespace CatalyticNC2.Sol_exists_balanced_system_pos
open Finset

theorem pow_facts (j : ℕ) : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) ∧ 1 ≤ 2 ^ (j + 1) :=
  ⟨by rw [pow_succ 2 (j + 1)]; ring, Nat.one_le_two_pow⟩

theorem ex_sigma (w : ℕ) (X : Finset (Fin w)) (h : ∃ j, InLevel (j + 2) X) :
    ∃ σ : ℕ → ℕ, IsCyclicOrder σ (X.map Fin.valEmbedding) ∧
      ∀ q < X.card, IsUnionOfIntervals 64 (cyclicArc σ X.card q ((X.card - 1) / 2)) := by
  obtain ⟨j, hc, hI⟩ := h
  obtain ⟨hp, hp1⟩ := pow_facts j
  have hsub : X.map Fin.valEmbedding ⊆ Finset.range w := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact Finset.mem_range.2 a.isLt
  have hodd : Odd (X.map Fin.valEmbedding).card := by
    rw [Finset.card_map, hc]
    exact ⟨2 ^ (j + 1) - 1, by omega⟩
  have := balanced_order w (X.map Fin.valEmbedding) hsub hodd hI
  rwa [Finset.card_map] at this

/-- The chosen cyclic order. -/
noncomputable def ord {w : ℕ} (hw : 0 < w) (X : Finset (Fin w)) (i : ℕ) : Fin w :=
  open Classical in
  if h : ∃ j, InLevel (j + 2) X then
    (if h' : Classical.choose (ex_sigma w X h) i < w then
      ⟨Classical.choose (ex_sigma w X h) i, h'⟩ else ⟨0, hw⟩)
  else ⟨0, hw⟩

end CatalyticNC2.Sol_exists_balanced_system_pos

open CatalyticNC2.Sol_exists_balanced_system_pos in
theorem solution (w : ℕ) (hw : 1 ≤ w) :
    ∃ ord : Finset (Fin w) → ℕ → Fin w, IsBalancedSystem ord := by
  refine ⟨ord hw, ?_⟩
  intro j X hX
  have h : ∃ j, InLevel (j + 2) X := ⟨j, hX⟩
  obtain ⟨hcyc, harc⟩ := Classical.choose_spec (ex_sigma w X h)
  have hval : ∀ i, i < X.card → ((ord hw X i : Fin w) : ℕ) = Classical.choose (ex_sigma w X h) i := by
    intro i hi
    have hm : Classical.choose (ex_sigma w X h) i ∈ X.map Fin.valEmbedding := by
      have := hcyc.mapsTo (x := i) (by
        rw [Finset.card_map]
        exact Finset.mem_coe.2 (Finset.mem_range.2 hi))
      exact Finset.mem_coe.1 this
    have hlt : Classical.choose (ex_sigma w X h) i < w := by
      rw [Finset.mem_map] at hm
      obtain ⟨a, _, ha⟩ := hm
      rw [← ha]
      exact a.isLt
    unfold ord
    rw [dif_pos h, dif_pos hlt]
  generalize Classical.choose (ex_sigma w X h) = σ at hcyc harc hval
  obtain ⟨hp, hp1⟩ := pow_facts j
  have hc := hX.1
  have hN : 0 < X.card := by omega
  have hbij : Set.BijOn (ord hw X) (Finset.range X.card) X := by
    unfold IsCyclicOrder at hcyc
    rw [Finset.card_map] at hcyc
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have := Finset.mem_coe.1 (hcyc.mapsTo hi)
      rw [Finset.mem_map] at this
      obtain ⟨a, ha, hae⟩ := this
      have : ord hw X i = a := Fin.ext (by rw [hval i hi']; exact hae.symm)
      rw [this]
      exact Finset.mem_coe.2 ha
    · intro i hi i' hi' he
      have h1 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have h2 := Finset.mem_range.1 (Finset.mem_coe.1 hi')
      apply hcyc.injOn hi hi'
      rw [← hval i h1, ← hval i' h2, he]
    · intro a ha
      obtain ⟨i, hi, hie⟩ := hcyc.surjOn (Finset.mem_coe.2
        (Finset.mem_map_of_mem Fin.valEmbedding (Finset.mem_coe.1 ha)))
      refine ⟨i, hi, Fin.ext ?_⟩
      rw [hval i (Finset.mem_range.1 (Finset.mem_coe.1 hi))]
      exact hie
  refine ⟨hbij, fun q => ⟨?_, ?_⟩⟩
  · unfold childArc
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi i' hi' he
    have h1 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have h2 := Finset.mem_range.1 (Finset.mem_coe.1 hi')
    have hm := hbij.injOn
      (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt (q + 1 + i) hN)))
      (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt (q + 1 + i') hN))) he
    have hm' : i ≡ i' [MOD X.card] := Nat.ModEq.add_left_cancel' (q + 1) hm
    unfold Nat.ModEq at hm'
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm'
  · have hk : 2 ^ (j + 1) - 1 = (X.card - 1) / 2 := by omega
    have he : (childArc (ord hw X) X.card (2 ^ (j + 1) - 1) q).map Fin.valEmbedding =
        cyclicArc σ X.card ((q + 1) % X.card) ((X.card - 1) / 2) := by
      unfold childArc cyclicArc
      rw [Finset.map_eq_image, Finset.image_image, hk]
      refine Finset.image_congr fun i _ => ?_
      simp only [Function.comp_apply, Fin.valEmbedding_apply]
      rw [hval _ (Nat.mod_lt _ hN), Nat.mod_add_mod]
    rw [he]
    exact harc _ (Nat.mod_lt _ hN)
