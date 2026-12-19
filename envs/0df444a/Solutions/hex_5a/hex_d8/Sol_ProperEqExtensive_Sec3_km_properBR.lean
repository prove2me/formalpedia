-- Prove2me | solution 1 for ProperEqExtensive.Sec3.km_properBR
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:12:05.979679+00:00
-- url     : https://prove2.me/submissions/0731e4ae-e7f6-4ed5-9ed8-95c99e6b9bb7

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem km_rank_lt {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (s s' : κ → ℝ)
    (hs' : s' ∈ V) (hlt : ip u s < ip u s') :
    (V.filter (fun t => ip u s' < ip u t)).card + 1 ≤ (V.filter (fun t => ip u s < ip u t)).card := by
  have hnot : s' ∉ V.filter (fun t => ip u s' < ip u t) := by simp
  rw [← Finset.card_insert_of_notMem hnot]
  apply Finset.card_le_card
  intro t ht
  rw [Finset.mem_insert] at ht
  rcases ht with rfl | ht
  · simp [hs', hlt]
  · rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, hlt.trans ht.2⟩

theorem km_properBR' {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (hV : V.Nonempty) (u : κ → ℝ)
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    IsEpsProperBRVert V u ε
      (∑ s ∈ V, (ε ^ (V.filter (fun s' => ip u s < ip u s')).card /
        ∑ t ∈ V, ε ^ (V.filter (fun s' => ip u t < ip u s')).card) • s) := by
  set r : (κ → ℝ) → ℕ := fun s => (V.filter (fun s' => ip u s < ip u s')).card with hr
  set Z := ∑ t ∈ V, ε ^ r t with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun t _ => pow_pos h0 _) hV
  refine ⟨fun s => ε ^ r s / Z, fun s _ => div_pos (pow_pos h0 _) hZpos, ?_, rfl, ?_⟩
  · rw [← Finset.sum_div]; exact div_self hZpos.ne'
  · intro s _ s' hs' hlt
    have hk := km_rank_lt V u s s' hs' hlt
    have hp : ε ^ r s ≤ ε ^ (r s' + 1) := pow_le_pow_of_le_one h0.le h1 hk
    rw [pow_succ] at hp
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hZpos.le
    linarith [mul_comm (ε ^ r s') ε]

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (hV : V.Nonempty) (u : κ → ℝ)
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    IsEpsProperBRVert V u ε
      (∑ s ∈ V, (ε ^ (V.filter (fun s' => ip u s < ip u s')).card /
        ∑ t ∈ V, ε ^ (V.filter (fun s' => ip u t < ip u s')).card) • s) :=
  ProperEqExtensive.Sec3.km_properBR' V hV u ε h0 h1
