-- Prove2me | solution 1 for BellRegret.Representation.theorem1_shift_increment
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:30.987947+00:00
-- url     : https://prove2.me/submissions/7b2f7f43-4d84-444b-9ad6-fdb4f53a93f8

import Definitions.hex_be.hex_6f.Def_BellRegret_Representation_Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
open BellRegret.Representation
set_option autoImplicit false

private theorem twoProb {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) :
    IsProbVec ![p, q] := by
  constructor
  · intro i
    fin_cases i
    · exact hp
    · exact hq
  · simpa [Fin.sum_univ_two] using hs

private theorem gapCal {c d c' d' : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (h : ∀ p q : ℝ, IsProbVec ![p, q] → p * c = q * d → p * c' = q * d') :
    d * c' = c * d' := by
  have hdc : 0 < d + c := add_pos_of_pos_of_nonneg hd hc
  have hv := twoProb (div_nonneg hd.le hdc.le) (div_nonneg hc hdc.le)
    (by rw [← add_div, div_self hdc.ne'])
  have he := h _ _ hv (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm d c])
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at he
  exact (div_left_inj' hdc.ne').mp he

private theorem skewPos {u : ℝ → ℝ → ℝ}
    (hx : ∀ y, StrictMono (fun x => u x y)) (hy : ∀ x, StrictAnti (fun y => u x y))
    {a b : ℝ} (h : b < a) : 0 < u a b - u b a :=
  sub_pos.mpr ((hy b h).trans (hx b h))

private theorem skewStep {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hA2 : Assumption2 u v) {a b c : ℝ} (hs : v b - v a = v c - v b) :
    u c b - u b c = u b a - u a b := by
  obtain ⟨h₁,h₂⟩ := hA2 a b c hs
  simp [Prefers, selectEU, Fin.sum_univ_two] at h₁ h₂
  linarith

private theorem preserveEU {u : ℝ → ℝ → ℝ} (hA3 : Assumption3 u id)
    {p : Fin 2 → ℝ} (hp : IsProbVec p) (h : ℝ) (A B C D : Fin 2 → ℝ)
    (he : selectEU u p A B = selectEU u p C D) :
    selectEU u p (fun i => A i + h) (fun i => B i + h) =
      selectEU u p (fun i => C i + h) (fun i => D i + h) := by
  let S := fun (a : Fin 2 → ℝ) (i : Fin 2) => a i + h
  have hs (a : Fin 2 → ℝ) : IsShift id (-h) (S a) a := fun i => by simp [S]
  apply le_antisymm
  · exact le_of_not_gt fun hl => he.not_gt
      (hA3 2 p _ _ _ _ _ _ _ _ (-h) hp (hs A) (hs B) (hs C) (hs D) hl)
  · exact le_of_not_gt fun hl => he.not_lt
      (hA3 2 p _ _ _ _ _ _ _ _ (-h) hp (hs C) (hs D) (hs A) (hs B) hl)

private theorem sameIncrement {u : ℝ → ℝ → ℝ}
    (hux : ∀ y, StrictMono (fun x => u x y)) (huy : ∀ x, StrictAnti (fun y => u x y))
    (hA2 : Assumption2 u id) (hA3 : Assumption3 u id) (h : ℝ)
    (x y z w : ℝ) (hc : u z w ≤ u x y) :
    u (x + h) (y + h) - u (z + h) (w + h) = u x y - u z w := by
  by_cases h0 : h = 0
  · simp [h0]
  have anchor : ∃ a b, 0 < u a b - u b a ∧
      u (a + h) (b + h) - u (b + h) (a + h) = u a b - u b a := by
    have hs := skewStep hA2 (a := 0) (b := h) (c := h + h) (by simp)
    rcases lt_or_gt_of_ne h0 with hn|hp
    · refine ⟨0, h, skewPos hux huy hn, ?_⟩
      rw [zero_add]
      linarith only [hs]
    · exact ⟨h, 0, skewPos hux huy hp, by simpa using hs⟩
  obtain ⟨a,b,hd,hstep⟩ := anchor
  apply mul_left_cancel₀ hd.ne'
  rw [mul_comm (u a b - u b a) (u x y - u z w)]
  apply gapCal (sub_nonneg.mpr hc) hd
  intro p q hv he
  have he' : selectEU u ![p,q] ![x,b] ![y,a] = selectEU u ![p,q] ![z,a] ![w,b] := by
    simp [selectEU, Fin.sum_univ_two]
    linarith only [he]
  have hs := preserveEU hA3 hv h _ _ _ _ he'
  simp [selectEU, Fin.sum_univ_two] at hs
  linarith only [hs, congrArg (fun t => q * t) hstep]

theorem solution (u : ℝ → ℝ → ℝ)
    (hux : ∀ y, StrictMono (fun x => u x y)) (huy : ∀ x, StrictAnti (fun y => u x y))
    (hA2 : Assumption2 u id) (hA3 : Assumption3 u id) :
    ∃ j : ℝ → ℝ, ∀ x y h : ℝ, u (x + h) (y + h) - u x y = j h := by
  refine ⟨fun h => u h h - u 0 0, fun x y h => ?_⟩
  rcases le_total (u 0 0) (u x y) with hs|hs
  · have hi := sameIncrement hux huy hA2 hA3 h x y 0 0 hs
    simp only [zero_add] at hi
    linarith only [hi]
  · have hi := sameIncrement hux huy hA2 hA3 h 0 0 x y hs
    simp only [zero_add] at hi
    linarith only [hi]
