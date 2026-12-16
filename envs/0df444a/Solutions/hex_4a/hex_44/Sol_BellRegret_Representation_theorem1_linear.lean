-- Prove2me | solution 1 for BellRegret.Representation.theorem1_linear
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:40:03.533488+00:00
-- url     : https://prove2.me/submissions/1d7d59e2-e40a-4bac-aac1-75a987baa696

import Definitions.hex_be.hex_6f.Def_BellRegret_Representation_Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Floor.Ring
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

private theorem realLinear (f : ℝ → ℝ) (ha : ∀ x y, f (x + y) = f x + f y)
    (M : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ M) : ∀ x, f x = f 1 * x := by
  have hf0 : f 0 = 0 := by
    have e := ha 0 0
    rw [add_zero] at e
    linarith only [e]
  let r : ℝ →+ ℝ :=
    { toFun := fun x => f x - f 1 * x
      map_zero' := by simp [hf0]
      map_add' := fun x y => by rw [ha, mul_add]; ring }
  have hr1 : r 1 = 0 := by change f 1 - f 1 * 1 = 0; ring
  have hri (z : ℤ) : r z = 0 := by
    simpa [zsmul_eq_mul, hr1] using map_zsmul r z (1 : ℝ)
  have hbound (x : ℝ) : r x ≤ M + |f 1| := by
    have he : r (Int.fract x) = r x := by rw [Int.fract, map_sub, hri, sub_zero]
    rw [← he]
    let t := Int.fract x
    have ht : 0 ≤ t := Int.fract_nonneg x
    have hu : t ≤ 1 := (Int.fract_lt_one x).le
    have hlow : -(f 1 * t) ≤ |f 1| := by
      apply (neg_le_abs _).trans
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_of_le_one_right (abs_nonneg _) hu
    change f t - f 1 * t ≤ _
    linarith only [hb t ht hu, hlow]
  have hn (x : ℝ) : r x ≤ 0 := by
    by_contra! hp
    obtain ⟨n,hn⟩ := exists_nat_gt ((M + |f 1|) / r x)
    have hlt := (div_lt_iff₀ hp).mp hn
    have hle := hbound (n • x)
    rw [map_nsmul, nsmul_eq_mul] at hle
    exact (not_lt.mpr hle) hlt
  intro x
  have hneg := hn (-x)
  rw [map_neg, neg_nonpos] at hneg
  exact sub_eq_zero.mp (le_antisymm (hn x) hneg)

theorem solution (u : ℝ → ℝ → ℝ)
    (hux : ∀ y, StrictMono (fun x => u x y)) (huy : ∀ x, StrictAnti (fun y => u x y))
    (hA2 : Assumption2 u id) (hA3 : Assumption3 u id) :
    ∃ α : ℝ, ∀ x y : ℝ, u x y = α * x + u 0 (y - x) := by
  let j (t : ℝ) := u t t - u 0 0
  have hi (x y h : ℝ) : u (x + h) (y + h) - u x y = j h := by
    unfold j
    rcases le_total (u 0 0) (u x y) with hs|hs
    · have he := sameIncrement hux huy hA2 hA3 h x y 0 0 hs
      simp only [zero_add] at he
      linarith only [he]
    · have he := sameIncrement hux huy hA2 hA3 h 0 0 x y hs
      simp only [zero_add] at he
      linarith only [he]
  have add (x y : ℝ) : j (x + y) = j x + j y := by
    have he := hi x x y
    unfold j at *
    linarith only [he]
  have bnd (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : j t ≤ u 1 0 - u 0 0 :=
    sub_le_sub (((huy t).antitone ht).trans ((hux 0).monotone hu)) le_rfl
  refine ⟨j 1, fun x y => ?_⟩
  have he := hi 0 (y - x) x
  rw [zero_add, sub_add_cancel, realLinear j add _ bnd] at he
  linarith only [he]
