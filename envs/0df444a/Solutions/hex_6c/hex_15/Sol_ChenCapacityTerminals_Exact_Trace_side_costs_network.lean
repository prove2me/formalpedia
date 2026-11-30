-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.side_costs_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:55.011206+00:00
-- url     : https://prove2.me/submissions/8e201e88-3f11-4add-b0d1-71bf7ffa7f28

import Theorems.hex_d0.hex_d8.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_example
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma tu_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- the cut of an image set in the matrix network equals the entering capacity -/
lemma tu_bridge {T : Type} [Fintype T] [DecidableEq T] (e : T → ℕ) (he : Function.Injective e)
    (cap : T → T → ℕ) (X : Finset T) :
    cut ⟨univ.image e, (univ : Finset T).toList.flatMap fun u =>
        (univ : Finset T).toList.map fun v => (⟨e u, e v, (cap u v : ℝ)⟩ : Arc)⟩ (X.image e) =
      ((∑ v ∈ X, ∑ u ∈ Xᶜ, cap u v : ℕ) : ℝ) := by
  unfold cut weight
  rw [tu_list_sum]
  simp only [List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  have hmem : ∀ u, e u ∈ X.image e ↔ u ∈ X := fun u => by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => he hwe ▸ hw, fun h => ⟨u, h, rfl⟩⟩
  have hin : ∀ u, e u ∈ univ.image e \ X.image e ↔ u ∉ X := fun u => by
    rw [mem_sdiff, hmem]; simp
  simp only [Finset.sum_map_toList, hin, hmem]
  push_cast
  rw [Finset.sum_comm]
  have hy : ∀ y, (∑ x, if x ∉ X ∧ y ∈ X then ((cap x y : ℕ) : ℝ) else 0) =
      if y ∈ X then ∑ x ∈ Xᶜ, ((cap x y : ℕ) : ℝ) else 0 := by
    intro y
    split_ifs with hyX
    · rw [← Finset.sum_filter]; congr 1; ext x; simp [hyX]
    · simp [hyX]
  simp_rw [hy]
  rw [← Finset.sum_filter]; congr 1; ext x; simp

theorem solution (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- a union of j whole pairs (excluding h) costs 17 j ...
    (∀ S : Finset (Fin P),
      cut G (S.biUnion fun i => ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ)) = 17 * S.card) ∧
    -- ... a side containing h (and not r) pays at least 87 ...
    (∀ X ⊆ G.vertices, 0 ∉ X → 1 ∈ X → 87 ≤ cut G X) ∧
    -- ... and any side splitting a pair pays at least 101
    (∀ X ⊆ G.vertices, ∀ i : Fin P,
      ((2 + 2 * (i : ℕ) ∈ X ∧ 3 + 2 * (i : ℕ) ∉ X) ∨ (3 + 2 * (i : ℕ) ∈ X ∧ 2 + 2 * (i : ℕ) ∉ X)) →
        101 ≤ cut G X) := by
  intro e G
  have he : Function.Injective e := by
    intro x y hxy
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩ <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hxy
    · cases x <;> cases y <;> simp_all
    · cases x <;> split_ifs at hxy <;> omega
    · cases y <;> split_ifs at hxy <;> omega
    · have : (i : ℕ) = j ∧ x = y := by
        cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [Fin.ext this.1, this.2]
  have hbr := tu_bridge e he Trace.cap
  obtain ⟨-, hunion, -, -, hh, hsplit, -⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_example P
  simp only [Trace.enter] at hunion hh hsplit
  have himg : ∀ Y ⊆ G.vertices, Y = (univ.filter fun v => e v ∈ Y).image e := by
    intro Y hY
    ext n
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hn
      obtain ⟨v, -, hv⟩ := mem_image.1 (hY hn)
      exact ⟨v, hv ▸ hn, hv⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  have hmem : ∀ (Y : Finset ℕ) (v : Trace.TV P), v ∈ (univ.filter fun w => e w ∈ Y) ↔ e v ∈ Y := by
    intro Y v; simp
  have ea : ∀ i : Fin P, e (.inr (i, true)) = 2 + 2 * (i : ℕ) := fun i => by simp [e]
  have eb : ∀ i : Fin P, e (.inr (i, false)) = 3 + 2 * (i : ℕ) := fun i => by simp [e]; ring
  refine ⟨fun S => ?_, fun X hX h0 h1 => ?_, fun X hX i hi => ?_⟩
  · have : (S.biUnion fun i => ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ)) =
        (S.biUnion fun i => ({.inr (i, true), .inr (i, false)} : Finset (Trace.TV P))).image e := by
      rw [biUnion_image]
      refine biUnion_congr rfl fun i _ => ?_
      rw [image_insert, image_singleton, ea, eb]
    rw [this, hbr, hunion]; push_cast; ring
  · rw [himg X hX, hbr]
    have := hh (univ.filter fun w => e w ∈ X) (by rw [hmem]; simpa [e] using h0)
      (by rw [hmem]; simpa [e] using h1)
    exact_mod_cast this
  · rw [himg X hX, hbr]
    rcases hi with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have := hsplit (univ.filter fun w => e w ∈ X) i true (by rw [hmem, ea]; exact ha)
        (by rw [hmem]; simpa [eb] using hb)
      exact_mod_cast this
    · have := hsplit (univ.filter fun w => e w ∈ X) i false (by rw [hmem, eb]; exact hb)
        (by rw [hmem]; simpa [ea] using ha)
      exact_mod_cast this
