-- Prove2me | solution 1 for ProperEqExtensive.Sec3.properBRVert_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:07:47.386303+00:00
-- url     : https://prove2.me/submissions/73fd9267-3310-4ab4-8b30-6afbe581a935

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive Classical

noncomputable def lev {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (s : κ → ℝ) : ℕ :=
  ((V.image (ip u)).filter (fun v => ip u s < v)).card

theorem lev_lt {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (s s' : κ → ℝ)
    (hs' : s' ∈ V) (hlt : ip u s < ip u s') : lev V u s' < lev V u s := by
  unfold lev
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨ip u s', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨s', hs', rfl⟩, hlt⟩
    · simp
  · intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, lt_trans hlt hv.2⟩

theorem properBRVert_exists' {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (hV : V.Nonempty)
    (u : κ → ℝ) (ε : ℝ) (hε : 0 < ε) : ∃ x, IsEpsProperBRVert V u ε x := by
  set δ : ℝ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  set w0 : (κ → ℝ) → ℝ := fun s => δ ^ lev V u s
  have hw0 : ∀ s, 0 < w0 s := fun s => pow_pos hδ0 _
  set Z := ∑ s ∈ V, w0 s
  have hZ : 0 < Z := Finset.sum_pos (fun s _ => hw0 s) hV
  refine ⟨∑ s ∈ V, (w0 s / Z) • s, fun s => w0 s / Z, fun s _ => div_pos (hw0 s) hZ, ?_, rfl, ?_⟩
  · rw [← Finset.sum_div, div_self hZ.ne']
  · intro s hs s' hs' hlt
    have hl := lev_lt V u s s' hs' hlt
    have key : w0 s ≤ δ * w0 s' := by
      show δ ^ lev V u s ≤ δ * δ ^ lev V u s'
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hδ0.le hδ1 hl
    have key2 : w0 s ≤ ε * w0 s' :=
      key.trans (mul_le_mul_of_nonneg_right hδε (hw0 s').le)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right key2 hZ.le

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (hV : V.Nonempty)
    (u : κ → ℝ) (ε : ℝ) (hε : 0 < ε) : ∃ x, IsEpsProperBRVert V u ε x :=
  ProperEqExtensive.Sec3.properBRVert_exists' V hV u ε hε
