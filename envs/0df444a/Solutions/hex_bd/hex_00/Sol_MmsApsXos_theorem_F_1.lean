-- Prove2me | solution 1 for MmsApsXos.theorem_F_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:33:46.987996+00:00
-- url     : https://prove2.me/submissions/f9ea077f-48cb-48f3-9b30-3073c46d1c16

import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
noncomputable section
open MmsApsXos Real
private lemma tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (x - a * log x) - (y - a * log y) ≤ (1 - a / x) * (x - y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha
  field_simp at this ⊢
  nlinarith

private def L (a e x : ℝ) := 3/(4*a)*(x-(e+a)*log x)
private def H (a e x : ℝ) := 1/(2*(1-3*a))*(x-(e+12*a-3)*log x)
private def dl (a e x : ℝ) := 3/(4*a)*(1-(e+a)/x)
private def dh (a e x : ℝ) := 1/(2*(1-3*a))*(1-(e+12*a-3)/x)
private def pot (a e b x : ℝ) := if x ≤ b then L a e x else L a e b + H a e x - H a e b
private lemma slope_cmp {a e x : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (hx : 3*a+e ≤ x) (hx0 : 0<x) : dl a e x ≤ dh a e x := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  unfold dl dh
  field_simp
  nlinarith [mul_nonneg (show 0≤11*a-3 by linarith) (sub_nonneg.mpr hx)]

private lemma pot_tan {a e b x y : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3) (he : 0≤e)
    (hb : 3*a+e ≤ b) (hy : 0<y) (hyx : y ≤ x) :
    pot a e b x - pot a e b y ≤
      (if 3*a ≤ x-e then dh a e x else dl a e x)*(x-y) := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  have hx := hy.trans_le hyx
  have hlt {z w : ℝ} (hz : 0<z) (hw : 0<w) : L a e z - L a e w ≤ dl a e z*(z-w) := by
    unfold L dl
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+a by linarith) hz hw)
      (by positivity : 0 ≤ 3/(4*a))]
  have hht {z w : ℝ} (hz : 0<z) (hw : 0<w) : H a e z - H a e w ≤ dh a e z*(z-w) := by
    unfold H dh
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+12*a-3 by linarith) hz hw)
      (by positivity : 0 ≤ 1/(2*(1-3*a)))]
  by_cases hxb : x ≤ b
  · simp only [pot,if_pos hxb,if_pos (hyx.trans hxb)]
    split
    next h => exact (hlt hx hy).trans (mul_le_mul_of_nonneg_right (slope_cmp ha ha1 (by linarith) hx) (sub_nonneg.mpr hyx))
    next => exact hlt hx hy
  · have hh : 3*a ≤ x-e := by linarith
    simp only [pot,if_neg hxb,if_pos hh]
    split
    next hyb =>
      have hb0 : 0<b := by linarith
      have hmono : dh a e b ≤ dh a e x := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1/(2*(1-3*a)))
        have := div_le_div_of_nonneg_left (show 0≤e+12*a-3 by linarith) hb0 (le_of_not_ge hxb)
        linarith
      have := mul_le_mul_of_nonneg_right ((slope_cmp ha ha1 hb hb0).trans hmono) (sub_nonneg.mpr hyb)
      linarith [hlt hb0 hy,hht hx hb0]
    next => linarith [hht hx hy]

private lemma fbar {a e b r β : ℝ} {n k : ℕ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (he : 0≤e) (hr : a+e < r) (hrβ : r≤β) (hb : 3*a+e ≤ b) (hn : 0<n)
    (ht : (k:ℝ)/n ≤ pot a e b β - pot a e b r) : r ≤ gammaF a n β e k := by
  have ha0 : 0<a := by linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr0 : 0<r := by linarith
  have hp : 0<1-3*a := by linarith
  have hi (j : ℕ) (hj : j+1 ≤ k) :
      r ≤ gammaF a n β e (j+1) ∧
      pot a e b β - pot a e b (gammaF a n β e (j+1)) ≤ (j:ℝ)/n := by
    induction j with
    | zero => simpa [gammaF] using hrβ
    | succ j ih =>
      obtain ⟨hx,hL⟩ := ih (by omega)
      let x := gammaF a n β e (j+1)
      let y := gammaF a n β e (j+2)
      let g := if 3*a ≤ x-e then dh a e x else dl a e x
      have hx0 : 0<x := hr0.trans_le hx
      have hlow : 0<x-e-a := by dsimp only [x]; linarith
      have hstep : g*(x-y)=1/(n:ℝ) := by
        dsimp only [g,y,gammaF]
        change (if 3*a ≤ x-e then _ else _)*(x-(if 3*a ≤ x-e then (1-2*(1-3*a)/((x-e-12*a+3)*n))*x else (1-4*a/(3*(x-e-a)*n))*x)) = _
        split
        next h =>
          have hne : x-e-12*a+3 ≠ 0 := by linarith
          change (1/(2*(1-3*a))*(1-(e+12*a-3)/x))*
            (x-(1-2*(1-3*a)/((x-e-12*a+3)*n))*x) = _
          rw [show 1-(e+12*a-3)/x = (x-e-12*a+3)/x by field_simp; ring]
          generalize hz : x-e-12*a+3 = z at hne ⊢
          field_simp
          ring
        next h =>
          dsimp [dl]
          field_simp
          ring
      have hg : 0<g := by
        dsimp only [g]
        split
        next h =>
          have hhi : (e+12*a-3)/x < 1 := (div_lt_one hx0).mpr (by linarith)
          exact mul_pos (by positivity) (sub_pos.mpr hhi)
        next =>
          exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hx0).mpr (by linarith)))
      have hyx : y ≤ x := by
        by_contra! hh
        nlinarith [mul_neg_of_pos_of_neg hg (sub_neg.mpr hh),one_div_pos.mpr hn']
      have hyr : r ≤ y := by
        by_contra! hh
        have htan := pot_tan ha ha1 he hb hr0 hx
        change pot a e b x - pot a e b r ≤ g*(x-r) at htan
        have hlt := mul_lt_mul_of_pos_left (show x-r < x-y by linarith) hg
        have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
        have ht' := (div_le_div_of_nonneg_right hj' hn'.le).trans ht
        rw [add_div] at ht'
        change pot a e b β - pot a e b x ≤ _ at hL
        linarith
      have htan := pot_tan ha ha1 he hb (hr0.trans_le hyr) hyx
      change pot a e b x - pot a e b y ≤ g*(x-y) at htan
      change pot a e b β - pot a e b x ≤ _ at hL
      refine ⟨hyr,?_⟩
      change pot a e b β - pot a e b y ≤ ((j+1:ℕ):ℝ)/n
      rw [Nat.cast_add_one,add_div]
      linarith
  cases k with
  | zero => exact hrβ
  | succ k => exact (hi k le_rfl).1

private lemma budget {q a t : ℝ} (hq :
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4))
    (hq1 : q<1/3) (ha : 3/11 ≤ a) (hat : a<t) (htq : t<q) :
    1 < L a 0 (3*q) + H a 0 1 - H a 0 (3*q) - L a 0 t := by
  have ha0 : 0<a := by linarith
  have ht0 : 0<t := by linarith
  have hq0 : 0<q := by linarith
  have hpa : 0<1-3*a := by linarith
  have hpq : 0<1-3*q := by linarith
  have hc : L q 0 (3*q) + H q 0 1 - H q 0 (3*q) - L q 0 q = 1 := by
    unfold L H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    rw [log_mul (by norm_num : (3:ℝ)≠0) hq0.ne'] at hq ⊢
    field_simp
    nlinarith [congrArg (fun r : ℝ => q*r) hq]
  have hlo : L q 0 (3*q)-L q 0 q ≤ L a 0 (3*q)-L a 0 q := by
    unfold L
    simp only [zero_add]
    field_simp
    nlinarith [mul_nonneg hq0.le (show 0≤q-a by linarith)]
  have hhi : H q 0 1-H q 0 (3*q) ≤ H a 0 1-H a 0 (3*q) := by
    have hl := log_le_sub_one_of_pos (show 0<3*q by positivity)
    unfold H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    field_simp
    nlinarith [mul_nonneg (show 0≤q-a by linarith) (show 0 ≤ 3*q-1-log (3*q) by linarith)]
  have hstrict : L a 0 t < L a 0 q := by
    apply mul_lt_mul_of_pos_left _ (by positivity : 0<3/(4*a))
    have htan := tangent ha0.le ht0 hq0
    have hd' : 0 < 1-a/t := sub_pos.mpr ((div_lt_one ht0).mpr hat)
    simp only [zero_add]
    nlinarith [mul_neg_of_pos_of_neg hd' (sub_neg.mpr htq)]
  linarith

theorem solution (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ) (x : ℝ) (hx : 0 < x)
    (hxρ : x < ρ - α) (ε δ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ nx : ℕ, ∀ n : ℕ, nx ≤ n → ∀ n0 : ℕ, n0 ≤ n →
      α + x ≤ gammaF α n (1 - δ n) (ε n) n0 - ε n := by
  let t := (α+x+ρ)/2
  have hxt : α+x<t := by dsimp [t]; linarith
  have htq : t<ρ := by dsimp [t]; linarith
  have hat : α<t := by linarith
  have ht3 : t≤3*ρ := by linarith
  have hbudget := budget hρ hρ3 hα hat htq
  have hb : Filter.Tendsto (fun n => 1-δ n) Filter.atTop (nhds 1) := by
    simpa using (Filter.Tendsto.const_sub 1 hδ0)
  have hpot : Filter.Tendsto (fun n => L α (ε n) (3*ρ) + H α (ε n) (1-δ n) -
        H α (ε n) (3*ρ) - L α (ε n) t)
      Filter.atTop (nhds (L α 0 (3*ρ) + H α 0 1 - H α 0 (3*ρ) - L α 0 t)) := by
    unfold L H
    apply Filter.Tendsto.sub
    · apply Filter.Tendsto.sub
      · apply Filter.Tendsto.add
        · exact (tendsto_const_nhds.sub ((hε0.add_const α).mul_const _)).const_mul _
        · exact (hb.sub (((hε0.add_const _).sub_const _).mul (hb.log (by norm_num)))).const_mul _
      · exact (tendsto_const_nhds.sub (((hε0.add_const _).sub_const _).mul_const _)).const_mul _
    · exact (tendsto_const_nhds.sub ((hε0.add_const _).mul_const _)).const_mul _
  apply Filter.eventually_atTop.mp
  filter_upwards [hpot.eventually (lt_mem_nhds hbudget),
    hε0.eventually (gt_mem_nhds (show 0<t-(α+x) by linarith)),
    hε0.eventually (gt_mem_nhds (show 0<3*ρ-3*α by linarith)),
    hb.eventually (lt_mem_nhds (show 3*ρ<1 by linarith)),Filter.eventually_ge_atTop 1] with n hpot he he' hb hn
  intro k hk
  have h := @fbar α (ε n) (3*ρ) t (1-δ n) n k hα (by linarith) (hε n).le
    (by linarith) (by linarith) (by linarith) hn
  have hkn : (k:ℝ)/(n:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hn : 0<(n:ℝ))).mpr (by exact_mod_cast hk)
  have hbgt : 3*ρ < 1-δ n := hb
  have hr := h (by simpa [pot,ht3,not_le.mpr hbgt] using hkn.trans hpot.le)
  linarith
