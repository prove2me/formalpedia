-- Prove2me | solution 1 for BellRegret.Representation.lemma1_linear
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:40:26.332838+00:00
-- url     : https://prove2.me/submissions/8dd7de04-ca9c-4bdf-96a5-639b180d9e92

import Definitions.hex_be.hex_6f.Def_BellRegret_Representation_Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

private theorem scaledGap {u : ℝ → ℝ → ℝ} {v s : ℝ → ℝ} {h : ℝ}
    (hA1 : Assumption1 u v) (hs : ∀ x, v (s x) = v x + h)
    (a b x y : ℝ) (hd : 0 < u a b - u b a) :
    (u a b - u b a) * (u (s x) (s y) - u (s y) (s x)) =
      (u x y - u y x) * (u (s a) (s b) - u (s b) (s a)) := by
  have aux (z w : ℝ) (hc : u w z ≤ u z w) :
      (u a b - u b a) * (u (s z) (s w) - u (s w) (s z)) =
      (u z w - u w z) * (u (s a) (s b) - u (s b) (s a)) := by
    apply gapCal (sub_nonneg.mpr hc) hd
    intro p q hp he
    let A : Fin 2 → ℝ := ![z,b]
    let B : Fin 2 → ℝ := ![w,a]
    have eq : selectEU u ![p,q] A B = selectEU u ![p,q] B A := by
      simp [A, B, selectEU, Fin.sum_univ_two]
      linarith only [he]
    have back (L : Fin 2 → ℝ) : IsShift v (-h) (s ∘ L) L :=
      fun i => by simp [hs]
    have he' : selectEU u ![p,q] (s ∘ A) (s ∘ B) = selectEU u ![p,q] (s ∘ B) (s ∘ A) := by
      apply le_antisymm
      · exact le_of_not_gt fun ht => eq.not_gt
          (hA1 2 _ _ _ _ _ (-h) hp (back A) (back B) ht)
      · exact le_of_not_gt fun ht => eq.not_lt
          (hA1 2 _ _ _ _ _ (-h) hp (back B) (back A) ht)
    simp [selectEU, Fin.sum_univ_two, A, B] at he'
    linarith only [he']
  rcases le_total (u y x) (u x y) with hxy|hyx
  · exact aux x y hxy
  · linarith only [aux y x hyx]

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

private theorem expGap {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} (s : ℝ → ℝ → ℝ)
    (hux : ∀ y, StrictMono (fun x => u x y)) (huy : ∀ x, StrictAnti (fun y => u x y))
    (hv : StrictMono v) (hA1 : Assumption1 u v) (hs : ∀ h t, v (s h t) = v t + h) :
    ∃ k : ℝ, ∀ h x y, u (s h x) (s h y) - u (s h y) (s h x) =
      (u x y - u y x) * Real.exp (k * h) := by
  let D (x y : ℝ) := u x y - u y x
  have hd : 0 < D 1 0 := skewPos hux huy zero_lt_one
  let B (h : ℝ) := D (s h 1) (s h 0) / D 1 0
  have bp (h : ℝ) : 0 < B h := by
    apply div_pos _ hd
    apply skewPos hux huy
    apply hv.lt_iff_lt.mp
    rw [hs, hs]
    exact add_lt_add_left (hv zero_lt_one) _
  have scale (h x y : ℝ) : D (s h x) (s h y) = D x y * B h := by
    unfold B
    rw [← mul_div_assoc, eq_div_iff hd.ne', mul_comm _ (D 1 0)]
    exact scaledGap hA1 (hs h) 1 0 x y hd
  have act (h t z : ℝ) : s (h + t) z = s t (s h z) := by
    apply hv.injective
    rw [hs, hs, hs, add_assoc]
  have mult (h t : ℝ) : B (h + t) = B h * B t := by
    apply mul_left_cancel₀ hd.ne'
    rw [← scale, ← mul_assoc, ← scale, ← scale, act, act]
  let f (h : ℝ) := Real.log (B h)
  have ha (h t : ℝ) : f (h + t) = f h + f t := by
    unfold f
    rw [mult, Real.log_mul (bp h).ne' (bp t).ne']
  have sm (x : ℝ) : Monotone fun h => s h x := by
    intro a b hab
    apply hv.le_iff_le.mp
    rw [hs, hs]
    exact add_le_add_right hab _
  have bound (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
      f t ≤ Real.log (D (s 1 1) (s 0 0) / D 1 0) := by
    apply Real.log_le_log (bp t)
    apply div_le_div_of_nonneg_right _ hd.le
    have hlo := sm 0 ht
    have hhi := sm 1 hu
    exact sub_le_sub (((huy _).antitone hlo).trans ((hux _).monotone hhi))
      (((huy _).antitone hhi).trans ((hux _).monotone hlo))
  refine ⟨f 1, fun h x y => ?_⟩
  have he : Real.exp (f 1 * h) = B h := by
    rw [← realLinear f ha _ bound h]
    exact Real.exp_log (bp h)
  rw [he]
  exact scale h x y

private theorem incAffine {v : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hl : ∀ x, v x = a * x + b) : StrictMono v := by
  intro x y h
  rw [hl, hl]
  exact add_lt_add_left (mul_lt_mul_of_pos_left h ha) _

theorem solution (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (hux : ∀ y, StrictMono (fun x => u x y)) (huy : ∀ x, StrictAnti (fun y => u x y))
    (hlin : ∃ a b : ℝ, 0 < a ∧ ∀ x, v x = a * x + b)
    (hA1 : Assumption1 u v) :
    ∃ c : ℝ, ∀ x y : ℝ,
      u x y - u y x = (u 0 (y - x) - u (y - x) 0) * Real.exp (-(c * x)) := by
  obtain ⟨a,b,ha,hl⟩ := hlin
  let s (h t : ℝ) := t + h / a
  have hs (h t : ℝ) : v (s h t) = v t + h := by
    unfold s
    rw [hl, hl, mul_add, mul_div_cancel₀ _ ha.ne']
    ring
  obtain ⟨k,hk⟩ := expGap s hux huy (incAffine ha hl) hA1 hs
  refine ⟨-(k * a), fun x y => ?_⟩
  have h := hk (a * x) 0 (y - x)
  have h0 : s (a * x) 0 = x := by unfold s; rw [mul_div_cancel_left₀ _ ha.ne', zero_add]
  have hy : s (a * x) (y - x) = y := by unfold s; rw [mul_div_cancel_left₀ _ ha.ne', sub_add_cancel]
  rw [h0, hy] at h
  rw [show -(-(k * a) * x) = k * (a * x) by ring]
  exact h
