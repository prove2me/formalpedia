-- Prove2me | solution 1 for HumanAIProd.example_5_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:57:02.657488+00:00
-- url     : https://prove2.me/submissions/b2b21ad5-3ddd-403d-9e1c-af3454825774

import Mathlib
import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

open HumanAIProd Set Filter

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩


private lemma capped {β γ s a q : ℝ} (hγ : 0 < γ) (hβ : γ < β) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    effort (fun x => min 1 (β*x)) (fun s a => s+a) γ s a q =
      if γ ≤ (1-q)*β then max (1/β-s) 0 else max (1/β-s-a) 0 := by
  let f := fun e => q*min 1 (β*(e+(s+a))) + (1-q)*min 1 (β*(e+s)) - γ*e
  have hp := hγ.trans hβ
  have hq0 := sub_nonneg.2 hq'
  have upper (e : ℝ) : f e ≤ 1 - γ*e := by
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (β*(e+(s+a)))) hq,
      mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (β*(e+s))) hq0]
  have mid (e : ℝ) : f e ≤ q + (1-q)*β*(e+s) - γ*e := by
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (β*(e+(s+a)))) hq,
      mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (β*(e+s))) hq0]
  have late (x : ℝ) (hx : 0 ≤ x) (hx' : 1/β-s ≤ x) (h : ∀ y, 0 ≤ y → y < x → f y ≤ f x) :
      largestMaximizer f = x := by
    have he : f x = 1 - γ*x := by
      have h1 : 1 ≤ β*(x+s) := (div_le_iff₀' hp).1 (by linarith)
      have h2 : 1 ≤ β*(x+(s+a)) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)
      unfold f
      rw [min_eq_left h1, min_eq_left h2]
      ring
    refine identify f x hx ?_ ?_
    · intro y hy
      rcases lt_or_ge y x with hl|hl
      · exact h y hy hl
      rw [he]
      exact (upper y).trans (by nlinarith)
    · intro y hy
      rw [he]
      exact (upper y).trans_lt (by nlinarith)
  unfold effort
  simp only [add_zero]
  split_ifs with hc
  · apply late _ (le_max_right _ _) (le_max_left _ _)
    intro y hy hl
    have h := (lt_max_iff.mp hl).resolve_right hy.not_gt
    rw [max_eq_left (hy.trans h.le)]
    have h1 : β*(1/β-s+s) = 1 := by rw [sub_add_cancel,mul_div_cancel₀ _ hp.ne']
    have h2 : 1 ≤ β*(1/β-s+(s+a)) := h1.ge.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)
    refine (mid y).trans ?_
    unfold f
    rw [min_eq_left h2, h1, min_self]
    linarith only [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h.le), congrArg (fun t => (1-q)*t) h1]
  · by_cases h : 1/β-s ≤ 0
    · rw [max_eq_right (by linarith : 1/β-s-a ≤ 0)]
      exact late _ le_rfl h (fun _ hy hy' => (hy.not_gt hy').elim)
    let x := max (1/β-s-a) 0
    have hx : 0 ≤ x := le_max_right _ _
    have hx' : x ≤ 1/β-s := max_le (by linarith) (by linarith)
    have hj : 1/β-s-a ≤ x := le_max_left _ _
    have he : f x = q + (1-q)*β*(x+s) - γ*x := by
      have h1 : β*(x+s) ≤ 1 := (le_div_iff₀' hp).1 (by linarith)
      have h2 : 1 ≤ β*(x+(s+a)) := (div_le_iff₀' hp).1 (by linarith)
      unfold f
      rw [min_eq_left h2, min_eq_right h1]
      ring
    have dec (y : ℝ) (hy : x < y) : f y < f x := by
      rw [he]
      exact (mid y).trans_lt (by linarith only [mul_pos (sub_pos.mpr (not_le.mp hc)) (sub_pos.mpr hy)])
    refine identify f x hx ?_ dec
    intro y hy
    rcases le_or_gt y x with hle | hle
    · rcases hle.eq_or_lt with rfl|hlt
      · exact le_rfl
      have hu := (lt_max_iff.mp hlt).resolve_right hy.not_gt
      have ht : β*(x+(s+a)) = 1 := by
        dsimp [x]
        rw [max_eq_left (hy.trans hu.le), show 1/β-s-a+(s+a) = 1/β by ring,mul_div_cancel₀ _ hp.ne']
      rw [he]
      unfold f
      linarith only [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (β*(y+(s+a)))) hq,
        mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (β*(y+s))) hq0,
        mul_nonneg (sub_nonneg.2 hβ.le) (sub_nonneg.2 hle),congrArg (fun t => q*t) ht]
    exact (dec y hle).le

private lemma weightPos {N : ℕ} {r : ℕ → ℝ} {μ : ℝ} (hr : ∀ i ∈ Finset.Icc 1 N, 0 < r i)
    (hμ : 0 < μ) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) : 0 < stationary N r μ i := by
  have pos (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : 0 < ∏ j ∈ Finset.Ico 1 k, r j / μ := by
    apply Finset.prod_pos
    intro j hj
    exact div_pos (hr j (by simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega)) hμ
  exact div_pos (pos i hi) (Finset.sum_pos pos ⟨i, hi⟩)

theorem solution (γ q sL sH : ℝ) (v : ℝ → ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hsL : 0 < sL) (hLH : sL < sH) (hsH : sH < 1) (hvL : v sL = 1 / 2)
    (hvH : v sH = 1) :
    (∀ s q', 0 < s → s < 1 → 0 ≤ q' → q' ≤ 1 →
        (0 < effort (fun x => min 1 x) (fun s a => s + a) γ s 1 q' ↔ γ ≤ 1 - q')) ∧
      (postA v q sL = q ∧ post0 v q sL = q) ∧
      (postA v q sH = 1 ∧ post0 v q sH = 0) ∧
      (1 - q < γ →
        effortV (fun x => min 1 x) γ v sL 1 q = 0 ∧
          effortV (fun x => min 1 x) γ v sH 1 q = (1 - q) * (1 - sH) ∧
          0 < (1 - q) * (1 - sH)) ∧
      (∀ (sM μ : ℝ) (lam : ℝ → ℝ), 1 - q < γ → sL < sM → sM < sH → v sM = 1 →
        (∀ e, 0 ≤ e → 0 < lam e) → StrictMonoOn lam (Ici 0) →
        lam 0 < μ → μ < lam ((1 - q) * (1 - sM)) →
        IsMultimodal 3 (piV (fun x => min 1 x) γ v lam μ 1 q 3
          (fun k => if k = 1 then sL else if k = 2 then sM else sH))) := by
  let p := fun x : ℝ => min 1 x
  let h := fun s a : ℝ => s+a
  have form (s r : ℝ) (hs : 0 < s) (hs' : s < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      effort p h γ s 1 r = if γ ≤ 1-r then 1-s else 0 := by
    simpa [p,h, max_eq_left (sub_pos.mpr hs').le, max_eq_right (neg_nonpos.2 hs.le)] using
      (capped (s:=s) hγ0 hγ1 (show (0:ℝ) ≤ 1 by norm_num) hr hr')
  have low : postA v q sL = q ∧ post0 v q sL = q := by
    unfold postA post0
    rw [hvL]
    rw [show (1:ℝ)-1/2 = 1/2 by ring, show q*(1/2)+(1-q)*(1/2) = 1/2 by ring]
    constructor <;> ring
  have high (s : ℝ) (hv : v s = 1) : postA v q s = 1 ∧ post0 v q s = 0 := by
    simp [postA,post0,hv,hq0.ne']
  have full (s : ℝ) (hs : 0 < s) (hs' : s < 1) (hv : v s = 1) :
      effortV p γ v s 1 q = (1-q)*(1-s) := by
    unfold effortV
    rw [(high s hv).1,(high s hv).2,form s 1 hs hs' zero_le_one le_rfl,
      form s 0 hs hs' le_rfl zero_le_one]
    simp [sig0,hv, hγ0.not_ge,hγ1.le]
  have none (hn : 1-q < γ) : effortV p γ v sL 1 q = 0 := by
    unfold effortV
    rw [low.1,low.2,form sL q hsL (hLH.trans hsH) hq0.le hq1.le,if_neg hn.not_ge]
    ring
  refine ⟨?_,low,high sH hvH,fun hq => ⟨none hq,full sH (hsL.trans hLH) hsH hvH,
    mul_pos (sub_pos.2 hq1) (sub_pos.2 hsH)⟩,?_⟩
  · intro s r hs hs' hr hr'
    change 0 < effort p h γ s 1 r ↔ _
    rw [form s r hs hs' hr hr']
    split <;> simp [*,sub_pos]
  · intro t μ lam hn ht ht' hv hp hm hμ hμ'
    let skills := fun k : ℕ => if k = 1 then sL else if k = 2 then t else sH
    let r := fun k => lam (effortV p γ v (skills k) 1 q)
    have ht0 := hsL.trans ht
    have ht1 := ht'.trans hsH
    have h1 : r 1 = lam 0 := by simp [r,skills,none hn]
    have h2 : r 2 = lam ((1-q)*(1-t)) := by simp [r,skills,full t ht0 ht1 hv]
    have pr (i : ℕ) (hi : i ∈ Finset.Icc 1 3) : 0 < r i := by
      apply hp
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi₁, hi₂⟩ := hi
      interval_cases i
      · simp [skills,none hn]
      · simp only [skills,show (2:ℕ) ≠ 1 by decide,if_false,if_true,full t ht0 ht1 hv]
        exact mul_nonneg (sub_nonneg.2 hq1.le) (sub_nonneg.2 ht1.le)
      · simp only [skills,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,if_false,
          full sH (hsL.trans hLH) hsH hvH]
        exact mul_nonneg (sub_nonneg.2 hq1.le) (sub_nonneg.2 hsH.le)
    have mu := (hp 0 le_rfl).trans hμ
    have recu (i : ℕ) (hi : 1 ≤ i) : stationary 3 r μ (i+1) = stationary 3 r μ i * (r i / μ) := by
      unfold stationary
      rw [Finset.prod_Ico_succ_top hi]
      ring
    have l : stationary 3 r μ 2 < stationary 3 r μ 1 := by
      rw [recu 1 le_rfl, h1]
      exact mul_lt_of_lt_one_right (weightPos pr mu (by decide)) ((div_lt_one mu).2 hμ)
    have u : stationary 3 r μ 2 < stationary 3 r μ 3 := by
      rw [recu 2 (by decide), h2]
      exact lt_mul_of_one_lt_right (weightPos pr mu (by decide)) ((one_lt_div mu).2 hμ')
    change ¬ IsUnimodal 3 (stationary 3 r μ)
    rintro ⟨k,hk,up,dn⟩
    rcases le_or_gt k 2 with h|h
    · exact u.not_ge (dn 2 (Finset.mem_Ico.mpr ⟨h,by decide⟩))
    · exact l.not_ge (up 1 (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩))
