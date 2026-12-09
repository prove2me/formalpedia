-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesPostJumpClip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:52:07.694544+00:00
-- url     : https://prove2.me/submissions/07dfd7fc-d285-4a99-bdbe-6eb9bf836e33

import Theorems.hex_fc.hex_1e.Thm_Noba2021_Bridges_stieltjesNullContact
import Mathlib
open MeasureTheory Set Filter Function
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (L R : StieltjesFunction ℝ) (a t : ℝ)
    (ha : 0 < a) (hband : ∀ s, Y s-L s+R s ∈ Icc 0 a)
    (hL : L.measure {s | Y s-L s+R s < a} = 0)
    (hR : R.measure {s | 0 < Y s-L s+R s} = 0) :
    let z := Y t-leftLim L t+leftLim R t
    L t-leftLim L t = max 0 (z-a) ∧ R t-leftLim R t = max 0 (-z) ∧
      Y t-L t+R t = min a (max 0 z) := by
  dsimp only
  let z := Y t-leftLim L t+leftLim R t
  let l := L t-leftLim L t
  let r := R t-leftLim R t
  let u := Y t-L t+R t
  have he : u = z-l+r := by dsimp [u,z,l,r]; ring
  have hl : 0 ≤ l := sub_nonneg.mpr (L.mono.leftLim_le le_rfl)
  have hr : 0 ≤ r := sub_nonneg.mpr (R.mono.leftLim_le le_rfl)
  have hu : u ∈ Icc 0 a := hband t
  have hL0 : u < a → l = 0 := fun h =>
    sub_eq_zero.mpr ((Noba2021.Bridges.stieltjesNullContact L _ hL).2.2 t h).symm
  have hR0 : 0 < u → r = 0 := fun h =>
    sub_eq_zero.mpr ((Noba2021.Bridges.stieltjesNullContact R _ hR).2.2 t h).symm
  change l = max 0 (z-a) ∧ r = max 0 (-z) ∧ u = min a (max 0 z)
  rcases lt_or_ge u a with h | h
  · have hl0 := hL0 h
    rcases lt_or_eq_of_le hu.1 with h' | h'
    · have hr0 := hR0 h'
      have hz : z = u := by linarith
      simp only [hl0,hr0,hz,max_eq_left (sub_nonpos.mpr h.le),
        max_eq_left (neg_nonpos.mpr h'.le),max_eq_right h'.le,min_eq_right h.le, and_self]
    · have hz : z ≤ 0 := by linarith
      rw [hl0,max_eq_left (sub_nonpos.mpr (hz.trans ha.le)),max_eq_right (neg_nonneg.mpr hz),
        max_eq_left hz,min_eq_right ha.le]
      exact ⟨rfl,by linarith,h'.symm⟩
  · have hu' : u = a := le_antisymm hu.2 h
    have hr0 := hR0 (by linarith)
    have hz : a ≤ z := by linarith
    rw [hr0,max_eq_right (sub_nonneg.mpr hz),max_eq_left (neg_nonpos.mpr (ha.le.trans hz)),
      max_eq_right (ha.le.trans hz),min_eq_left hz]
    exact ⟨by linarith,rfl,hu'⟩
