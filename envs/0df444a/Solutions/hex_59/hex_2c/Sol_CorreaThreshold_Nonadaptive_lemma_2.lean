-- Prove2me | solution 1 for CorreaThreshold.Nonadaptive.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T11:27:28.40532+00:00
-- url     : https://prove2.me/submissions/7d6223c2-6782-4868-bcad-e7e2653048c2

import Mathlib
import Definitions.hex_2e.hex_9e.Def_CorreaThreshold_Nonadaptive_Bernoulli

open CorreaThreshold.Nonadaptive

private theorem h_one {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / ((1:ℝ)-1+Real.exp 1/2)) :
    0 ≤ h 1 x := by
  let e := Real.exp 1
  have eh : e < 2.72 := by dsimp [e]; linarith [Real.exp_one_lt_d9]
  have el : 2.7 < e := by dsimp [e]; linarith [Real.exp_one_gt_d9]
  have ep : 0 < e := by linarith
  have ex : x*e ≤ 2 := by
    change x ≤ 1 / (1-1+e/2) at hx'
    rw [sub_self,zero_add,le_div_iff₀ (by positivity)] at hx'
    linarith
  have x1 : x ≤ 1 := by nlinarith [mul_nonneg hx (show 0 ≤ e-2 by linarith)]
  have hd : 0 < 2-(e-2)*x := by nlinarith [mul_nonneg (sub_nonneg.mpr x1) (show 0 ≤ e-2 by linarith)]
  have hxlast : 0 ≤ e*(3-e) - (e-2)*x := by
    nlinarith [mul_nonneg (show 0 ≤ e-2.7 by linarith) (show 0 ≤ 3-e by linarith),
      mul_nonneg (show 0 ≤ e-2 by linarith) (sub_nonneg.mpr x1)]
  have eq : h 1 x * (2*e*(2-(e-2)*x)) = x*(2-e*x)*(e*(3-e)-(e-2)*x) := by
    unfold h; simp only [Nat.cast_one]; change (1/((1:ℝ)+1)-(1-x)^(1+1)/((1:ℝ)+1)-((e-1)/2)*x+
      ((e-1)*(e-2)*1/(e*(2-(e-2)*x)))*x^2)*_ = _
    generalize hD : 2-(e-2)*x = D at hd ⊢
    field_simp [hd.ne']; rw [← hD]; ring
  apply nonneg_of_mul_nonneg_left (b := 2*e*(2-(e-2)*x)) _ (by positivity)
  rw [eq]; exact mul_nonneg (mul_nonneg hx (by linarith)) hxlast

private theorem transform {n : ℕ} {x y : ℝ} (hn : 1 ≤ n) (hy : y ∈ Set.Icc (0:ℝ) 1) (hy' : y < 1)
    (hx : 0 < x) (hx' : 0 < 2-(Real.exp 1-2)*x)
    (rel : x*(2*n+(Real.exp 1-2)*(1-y)) = 2*(1-y)) :
    (1-Real.exp (-1) ≤ phi n y) ↔ 0 ≤ h n x := by
  let e := Real.exp 1
  have ep : 0 < e := Real.exp_pos _
  have he : 0 ≤ e-2 := by linarith [Real.exp_one_gt_two]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have ha : 0 < 2+(e-2)*y := by nlinarith [mul_nonneg he hy.1]
  have hb : 0 < 2*n+(e-2)*(1-y) := by nlinarith [mul_nonneg he (sub_nonneg.mpr hy.2)]
  have hc : 0 < 1-y := sub_pos.mpr hy'
  have hD : 0 < 2-(e-2)*x := hx'
  change x*(2*n+(e-2)*(1-y)) = 2*(1-y) at rel
  have r : 2*(1-y)/(2*n+(e-2)*(1-y)) = x := (div_eq_iff hb.ne').mpr rel.symm
  have ry : (1-y)*(2-(e-2)*x) = 2*n*x := by linarith only [rel]
  have eq : (phi n y - (1-Real.exp (-1))) * (x*(2+(e-2)*y)/2) = h n x := by
    rw [phi,if_neg hy'.ne,Real.exp_neg,h]
    change (2/(2+(e-2)*y)*((2*n+(e-2)*(1-y))/(2*(n+1)*(1-y)))*
      (1-(1-2*(1-y)/(2*n+(e-2)*(1-y)))^(n+1))-(1-e⁻¹))*_ = _
    rw [r]
    change _ = 1/(n+1)-(1-x)^(n+1)/(n+1)-(e-1)/2*x + ((e-1)*(e-2)*n)/(e*(2-(e-2)*x))*x^2
    set z := (1-x)^(n+1)
    have hf : ((2*n+(e-2)*(1-y))/(2*(n+1)*(1-y))) * x = 1/(n+1) := by
      field_simp; linarith only [rel]
    have key : (e-1)/e * x*(2+(e-2)*y)/2 =
        (e-1)/2*x - ((e-1)*(e-2)*n)/(e*(2-(e-2)*x))*x^2 := by
      have ratio : (n:ℝ)*x/(2-(e-2)*x) = (1-y)/2 := by
        apply (div_eq_iff hD.ne').2
        linarith only [ry]
      calc
        _ = (e-1)/2*x - ((e-1)*(e-2)*x/e)*((1-y)/2) := by field_simp <;> ring
        _ = _ := by rw [← ratio,div_mul_eq_div_div]; ring
    calc
      _ = (((2*n+(e-2)*(1-y))/(2*(n+1)*(1-y)))*x)*(1-z) -
          (e-1)/e*x*(2+(e-2)*y)/2 := by field_simp <;> ring
      _ = _ := by rw [hf,key]; ring
  rw [← eq]
  rw [mul_nonneg_iff_of_pos_right (by positivity),sub_nonneg]

theorem solution :
    (∀ n : ℕ, 2 ≤ n → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      1 - Real.exp (-1) ≤ phi n y) ↔
    (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ)
      (1 / ((n : ℝ) - 1 + Real.exp 1 / 2)), 0 ≤ h n x) := by
  let e := Real.exp 1
  have he : 0 < e-2 := sub_pos.mpr Real.exp_one_gt_two
  have ep : 0 < e := Real.exp_pos _
  have e3 : e ≤ 3 := by dsimp [e]; linarith [Real.exp_one_lt_d9]
  constructor
  · intro hp n hn x hx
    by_cases h1 : n=1
    · subst n; exact h_one hx.1 (by simpa using hx.2)
    by_cases hx0 : x=0
    · subst x; simp [h]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have cap : x*((n:ℝ)-1+e/2) ≤ 1 := (le_div_iff₀ (by linarith)).mp hx.2
    have hpos := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hrel : 2*n*x ≤ 2-(e-2)*x := by linarith only [cap]
    have hd : 0 < 2-(e-2)*x := lt_of_lt_of_le (by positivity) hrel
    let y := 1-2*n*x/(2-(e-2)*x)
    have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ((div_le_one hd).mpr hrel),sub_le_self _ (by positivity)⟩
    have hlt : y < 1 := sub_lt_self _ (div_pos (by positivity) hd)
    apply (transform hn hy hlt hpos hd ?_).mp (hp n (by omega) y hy)
    change x*(2*n+(e-2)*(1-y))=2*(1-y)
    have hyx : (1-y)*(2-(e-2)*x) = 2*n*x := by
      dsimp only [y]; rw [sub_sub_cancel,div_mul_cancel₀ _ hd.ne']
    linarith only [hyx]
  · intro hh n hn y hy
    by_cases h1 : y=1
    · subst y; simp only [phi, if_pos rfl, Real.exp_neg]
      change 1-e⁻¹ ≤ 2/e
      apply (le_div_iff₀ ep).mpr
      field_simp; linarith
    have hp := sub_pos.mpr (lt_of_le_of_ne hy.2 h1)
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    let D := 2*n+(e-2)*(1-y)
    have hD : 0 < D := by dsimp [D]; nlinarith [mul_nonneg he.le hp.le]
    let x := 2*(1-y)/D
    have hpos : 0 < x := div_pos (by positivity) hD
    have rel : x*D=2*(1-y) := div_mul_cancel₀ _ hD.ne'
    have cap : x ≤ 1/((n:ℝ)-1+e/2) := by
      rw [le_div_iff₀ (by linarith)]
      dsimp [x]
      rw [div_mul_eq_mul_div,div_le_iff₀ hD]
      dsimp [D]
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by linarith) hy.1]
    have hd : 0 < 2-(e-2)*x := by
      have hc := (le_div_iff₀ (by linarith)).mp cap
      nlinarith [mul_pos (show 0 < (n:ℝ) by linarith) hpos]
    exact (transform (by omega : 1 ≤ n) hy (lt_of_le_of_ne hy.2 h1) hpos hd rel).mpr (hh n (by omega) x ⟨hpos.le,cap⟩)
