-- Prove2me | solution 1 for MmsApsXos.theorem_C_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:35:21.416262+00:00
-- url     : https://prove2.me/submissions/54afd786-0f69-40a4-b084-f230cddb8790

import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
open MmsApsXos Real
private lemma tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (x - a * log x) - (y - a * log y) ≤ (1 - a / x) * (x - y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha
  field_simp at this ⊢
  nlinarith

private lemma barrier {α ε r b : ℝ} {n k : ℕ} (hn : 0 < n) (ha : α < 1)
    (hs : 0 ≤ ε + α) (hr : ε + α ≤ r) (hr0 : 0 < r) (hb : r ≤ b)
    (ht : (k:ℝ) * ((1-α)/(2*n)) ≤ (b-(ε+α)*log b) - (r-(ε+α)*log r)) :
    r ≤ gammaE α n b ε k := by
  let L := fun x => x - (ε+α)*log x
  let c := (1-α)/(2*n)
  have hc : 0 < c := by positivity [c,sub_pos.mpr ha]
  have hi (j : ℕ) (hj : j+1 ≤ k) :
      r ≤ gammaE α n b ε (j+1) ∧
      L b - L (gammaE α n b ε (j+1)) ≤ (j:ℝ)*c := by
    induction j with
    | zero => simpa [gammaE] using hb
    | succ j ih =>
      obtain ⟨hx,hL⟩ := ih (by omega)
      let x := gammaE α n b ε (j+1)
      have hx0 : 0 < x := hr0.trans_le hx
      have ht' : ((j:ℝ)+2)*c ≤ L b-L r := by
        have hj' : (j:ℝ)+1+1 ≤ (k:ℝ) := by exact_mod_cast hj
        have hxk : (j:ℝ)+2 ≤ (k:ℝ) := by linarith
        exact (mul_le_mul_of_nonneg_right hxk hc.le).trans ht
      have hxgt : ε+α < x := by
        by_contra! h
        have he : x = r := le_antisymm (h.trans hr) hx
        change L b - L x ≤ _ at hL
        rw [he] at hL
        linarith
      let y := (1 - (1-α)/(2*(x-ε-α)*n))*x
      have hstep : (1-(ε+α)/x)*(x-y) = c := by
        dsimp [y,c]
        have hne : x-ε-α ≠ 0 := by linarith
        field_simp
        ring
      have hfac : 0 < 1-(ε+α)/x := sub_pos.mpr ((div_lt_one hx0).mpr hxgt)
      have hyr : r ≤ y := by
        by_contra! hy
        have htan := tangent hs hx0 hr0
        have hlt := mul_lt_mul_of_pos_left (show x-r < x-y by linarith) hfac
        change L b - L x ≤ _ at hL
        change L x - L r ≤ _ at htan
        linarith
      have htan := tangent hs hx0 (hr0.trans_le hyr)
      change L x - L y ≤ _ at htan
      change L b - L x ≤ _ at hL
      change r ≤ y ∧ L b - L y ≤ ((j+1:ℕ):ℝ)*c
      refine ⟨hyr,?_⟩
      push_cast
      linarith
  cases k with
  | zero => exact hb
  | succ k => exact (hi k le_rfl).1

private lemma gap {α ρ t : ℝ} (ha : 0 ≤ α) (ha1 : α < 1)
    (ht : α < t) (htr : t < ρ)
    (heq : 2*(1-ρ+α*log ρ) = 1-α) :
    t < 1 ∧ (1-α)/2 < 1 - (t-α*log t) := by
  have ht0 : 0 < t := ha.trans_lt ht
  have hr0 := ht0.trans htr
  have hρ1 : ρ ≤ 1 := by
    by_contra! h
    have htan := tangent ha (by norm_num : (0:ℝ)<1) hr0
    simp at htan
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr ha1) (sub_neg.mpr h)]
  refine ⟨htr.trans_le hρ1,?_⟩
  have ht' := sub_pos.mpr ((div_lt_one ht0).mpr ht)
  have htan := tangent ha ht0 hr0
  nlinarith [mul_neg_of_pos_of_neg ht' (sub_neg.mpr htr)]


theorem solution (α ρ : ℝ) (hα : 1 / 4 ≤ α) (hα' : α < 3 / 11)
    (hρ : 2 * (1 - ρ + α * Real.log ρ) = 1 - α)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n → α + (ρ - α) / 2 ≤ gammaE α n (1 - δ n) (ε n) n - ε n := by
  have ha : 0 ≤ α := by linarith
  have hext : ∃ t : ℝ, α < t ∧ α+(ρ-α)/2 < t ∧ t<1 ∧
        (1-α)/2 < 1-(t-α*log t) := by
    by_cases hr : α < ρ
    · let t := (α+3*ρ)/4
      have ht : α+(ρ-α)/2<t := by dsimp [t]; linarith
      have ht' : t<ρ := by dsimp [t]; linarith
      exact ⟨t,by linarith,ht,gap ha (by linarith) (by linarith) ht' hρ⟩
    · have hlog : -(4/3 : ℝ)<log (3/11) := by
        have h := one_sub_inv_le_log_of_pos (by norm_num : 0<(12/11:ℝ))
        norm_num at h
        rw [show (3/11:ℝ) = (12/11)/(2*2) by norm_num,log_div (by norm_num) (by norm_num),
          log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_two_lt_d9]
      refine ⟨3/11,hα',by linarith,by norm_num,?_⟩
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hlog.le)]
  obtain ⟨t,hat,ht,ht1,hbudget⟩ := hext
  have ht0 := ha.trans_lt hat
  have hb : Filter.Tendsto (fun n => 1-δ n) Filter.atTop (nhds 1) := by
    simpa using (Filter.Tendsto.const_sub 1 hδ0)
  have hs : Filter.Tendsto (fun n => ε n+α) Filter.atTop (nhds α) := by
    simpa using hε0.add_const α
  have hpot : Filter.Tendsto (fun n => (1-δ n-(ε n+α)*log (1-δ n)) -
        (t-(ε n+α)*log t)) Filter.atTop (nhds (1-(t-α*log t))) := by
    simpa using (hb.sub (hs.mul (hb.log (by norm_num)))).sub
      ((tendsto_const_nhds (x := t)).sub (hs.mul_const (log t)))
  have hev : ∀ᶠ n in Filter.atTop, ∀ k : ℕ, k ≤ n → α+(ρ-α)/2 ≤ gammaE α n (1-δ n) (ε n) k - ε n := by
    filter_upwards [hpot.eventually (lt_mem_nhds hbudget),hb.eventually (lt_mem_nhds ht1),
      hε0.eventually (gt_mem_nhds (show 0 < t-(α+(ρ-α)/2) by linarith)),hε0.eventually (gt_mem_nhds (sub_pos.mpr hat)),Filter.eventually_ge_atTop 1] with n hn hbt he heα hn1
    intro k hk
    have hn0 : 0 < n := by omega
    have hbnd := @barrier α (ε n) t (1-δ n) n k hn0 (by linarith) (by linarith [hε n])
      (by linarith) ht0 hbt.le
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
    have hc : 0 ≤ (1-α)/(2*(n:ℝ)) := by positivity [show 0 < 1-α by linarith]
    have hkbd : (k:ℝ)*((1-α)/(2*n)) ≤ (1-α)/2 := by
      calc
        _ ≤ (n:ℝ)*((1-α)/(2*n)) := mul_le_mul_of_nonneg_right hk' hc
        _ = _ := by field_simp
    linarith [hbnd (hkbd.trans hn.le)]
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N,fun n hn => hN n hn n le_rfl⟩
