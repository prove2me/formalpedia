-- Prove2me | solution 1 for OrderedExperts.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:30:28.256695+00:00
-- url     : https://prove2.me/submissions/c3771a49-5ef6-4dbc-a418-6541cfdacc1f

import Definitions.hex_d3.hex_7b.Def_OrderedExperts_massCC
import Definitions.hex_66.hex_1a.Def_OrderedExperts_massOC
import Definitions.hex_6b.hex_14.Def_OrderedExperts_bigLambda
import Definitions.hex_13.hex_2f.Def_OrderedExperts_IsFloored
open Finset

lemma oe5_log_ineq {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t - s) / t ≤ Real.log t - Real.log s := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have h := Real.one_sub_inv_le_log_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne', inv_div] at h
  have e : (t - s) / t = 1 - s / t := by field_simp
  linarith

lemma oe5_F_step {p x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hxy : x ≤ y) :
    p * (y - x) / (y * (p + y)) ≤
      (Real.log (p + x) - Real.log x) - (Real.log (p + y) - Real.log y) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have key := Real.one_sub_inv_le_log_of_pos (show 0 < (p + x) * y / (x * (p + y)) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hy.ne',
    Real.log_mul hx.ne' (by positivity), inv_div] at key
  have e : 1 - x * (p + y) / ((p + x) * y) = p * (y - x) / ((p + x) * y) := by
    field_simp; ring
  have h1 : p * (y - x) / (y * (p + y)) ≤ p * (y - x) / ((p + x) * y) := by
    apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  linarith

lemma oe5_CC_eq (π : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    OrderedExperts.massCC π a b = π a + OrderedExperts.massOC π a b := by
  unfold OrderedExperts.massCC OrderedExperts.massOC
  rw [Finset.Icc_eq_cons_Ioc h, Finset.sum_cons]

lemma oe5_OC_eq (π : ℕ → ℝ) (a b : ℕ) :
    OrderedExperts.massOC π a b = OrderedExperts.massCC π (a + 1) b := by
  unfold OrderedExperts.massCC OrderedExperts.massOC
  rw [Finset.Icc_add_one_left_eq_Ioc]

lemma oe5_CC_pos (π : ℕ → ℝ) (m : ℕ) (hpos : ∀ j ∈ Icc 1 m, 0 < π j) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbm : b ≤ m) : 0 < OrderedExperts.massCC π a b := by
  unfold OrderedExperts.massCC
  apply Finset.sum_pos
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    exact hpos i (by simp only [Finset.mem_Icc]; omega)
  · exact ⟨a, by simp only [Finset.mem_Icc]; omega⟩

lemma oe5_inner (π : ℕ → ℝ) (m : ℕ) (hpos : ∀ j ∈ Icc 1 m, 0 < π j) {a r : ℕ}
    (ha : 1 ≤ a) (har : a < r) (hrm : r ≤ m) :
    ∑ b ∈ Icc r m, π a * π b /
        (OrderedExperts.massOC π a b * OrderedExperts.massCC π a b) ≤
      π a / OrderedExperts.massCC π a r +
        (Real.log (OrderedExperts.massCC π a r) - Real.log (OrderedExperts.massOC π a r)) := by
  have hpa : 0 < π a := hpos a (by simp only [Finset.mem_Icc]; omega)
  have hO : ∀ b, a < b → b ≤ m → 0 < OrderedExperts.massOC π a b := by
    intro b h1 h2
    rw [oe5_OC_eq]; exact oe5_CC_pos π m hpos (by omega) h1 h2
  have main : ∀ N, r ≤ N → N ≤ m →
      ∑ b ∈ Icc r N, π a * π b /
          (OrderedExperts.massOC π a b * OrderedExperts.massCC π a b) ≤
        π a / OrderedExperts.massCC π a r +
          (Real.log (OrderedExperts.massCC π a r) - Real.log (OrderedExperts.massOC π a r)) -
          (Real.log (OrderedExperts.massCC π a N) - Real.log (OrderedExperts.massOC π a N)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hOr := hO r har hrm
      have hCr : 0 < OrderedExperts.massCC π a r := oe5_CC_pos π m hpos ha har.le hrm
      have hle : π r ≤ OrderedExperts.massOC π a r := by
        unfold OrderedExperts.massOC
        apply Finset.single_le_sum (f := π) (fun i hi => (hpos i (by
          simp only [Finset.mem_Ioc] at hi; simp only [Finset.mem_Icc]; omega)).le)
        simp only [Finset.mem_Ioc]; omega
      have : π a * π r / (OrderedExperts.massOC π a r * OrderedExperts.massCC π a r) ≤
          π a / OrderedExperts.massCC π a r := by
        rw [div_le_div_iff₀ (by positivity) hCr]
        have := mul_le_mul_of_nonneg_left hle hpa.le
        nlinarith
      linarith
    | succ N hrN ih =>
      intro hNm
      rw [Finset.sum_Icc_succ_top (by omega)]
      have ih' := ih (by omega)
      have hx := hO N (by omega) (by omega)
      have hstepO : OrderedExperts.massOC π a (N + 1) =
          OrderedExperts.massOC π a N + π (N + 1) := by
        unfold OrderedExperts.massOC; rw [Finset.sum_Ioc_succ_top (by omega)]
      have hp1 : 0 < π (N + 1) := hpos (N + 1) (by simp only [Finset.mem_Icc]; omega)
      have step := oe5_F_step hpa hx (show OrderedExperts.massOC π a N ≤
        OrderedExperts.massOC π a (N + 1) by rw [hstepO]; linarith)
      rw [← oe5_CC_eq π (show a ≤ N by omega), ← oe5_CC_eq π (show a ≤ N + 1 by omega)] at step
      have e : π a * π (N + 1) /
          (OrderedExperts.massOC π a (N + 1) * OrderedExperts.massCC π a (N + 1)) =
          π a * (OrderedExperts.massOC π a (N + 1) - OrderedExperts.massOC π a N) /
          (OrderedExperts.massOC π a (N + 1) * OrderedExperts.massCC π a (N + 1)) := by
        rw [hstepO]; ring_nf
      linarith
  have hm := main m hrm le_rfl
  have hFm : 0 ≤ Real.log (OrderedExperts.massCC π a m) - Real.log (OrderedExperts.massOC π a m) := by
    have hOm := hO m (by omega) le_rfl
    rw [sub_nonneg, oe5_CC_eq π (show a ≤ m by omega)]
    apply Real.log_le_log hOm; linarith
  linarith

lemma oe5_outer (π : ℕ → ℝ) (m : ℕ) (hpos : ∀ j ∈ Icc 1 m, 0 < π j) {r : ℕ}
    (hr : 2 ≤ r) (hrm : r ≤ m) :
    ∑ a ∈ Ico 1 r, ∑ b ∈ Icc r m, π a * π b /
        (OrderedExperts.massOC π a b * OrderedExperts.massCC π a b) ≤
      2 * (Real.log (OrderedExperts.massCC π 1 r) - Real.log (π r)) := by
  set L : ℕ → ℝ := fun a => Real.log (OrderedExperts.massCC π a r) with hL
  have h1 : ∀ a ∈ Ico 1 r, ∑ b ∈ Icc r m, π a * π b /
      (OrderedExperts.massOC π a b * OrderedExperts.massCC π a b) ≤ 2 * (L a - L (a + 1)) := by
    intro a ha
    simp only [Finset.mem_Ico] at ha
    have hi := oe5_inner π m hpos ha.1 ha.2 hrm
    have hs := oe5_CC_pos π m hpos (show 1 ≤ a + 1 by omega) (show a + 1 ≤ r by omega) hrm
    have hsplit : OrderedExperts.massCC π a r = π a + OrderedExperts.massCC π (a + 1) r := by
      rw [oe5_CC_eq π (show a ≤ r by omega), oe5_OC_eq]
    have hli := oe5_log_ineq hs (show OrderedExperts.massCC π (a + 1) r ≤
        OrderedExperts.massCC π a r by
      rw [hsplit]; linarith [hpos a (by simp only [Finset.mem_Icc]; omega)])
    rw [hsplit, add_sub_cancel_right, ← hsplit] at hli
    rw [oe5_OC_eq] at hi
    simp only [hL]
    linarith
  calc _ ≤ ∑ a ∈ Ico 1 r, 2 * (L a - L (a + 1)) := Finset.sum_le_sum h1
    _ = 2 * (L 1 - L r) := by
      rw [← Finset.mul_sum]
      have := Finset.sum_Ico_sub (f := L) (show 1 ≤ r by omega)
      congr 1
      rw [show ∑ a ∈ Ico 1 r, (L a - L (a + 1)) = -∑ a ∈ Ico 1 r, (L (a + 1) - L a) by
        rw [← Finset.sum_neg_distrib]; congr 1; ext; ring]
      linarith
    _ = _ := by
      simp only [hL]
      congr 2
      unfold OrderedExperts.massCC; rw [Finset.Icc_self, Finset.sum_singleton]

lemma oe5_anchor (π : ℕ → ℝ) (m : ℕ) (hpos : ∀ j ∈ Icc 1 m, 0 < π j) (hm : 1 ≤ m) :
    ∑ a ∈ Icc 1 m, π a / OrderedExperts.massCC π 1 a ≤
      1 + Real.log (OrderedExperts.massCC π 1 m) - Real.log (π 1) := by
  have main : ∀ N, 1 ≤ N → N ≤ m → ∑ a ∈ Icc 1 N, π a / OrderedExperts.massCC π 1 a ≤
      1 + Real.log (OrderedExperts.massCC π 1 N) - Real.log (π 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      have hp := hpos 1 (by simp only [Finset.mem_Icc]; omega)
      have e : OrderedExperts.massCC π 1 1 = π 1 := by
        unfold OrderedExperts.massCC; rw [Finset.Icc_self, Finset.sum_singleton]
      rw [Finset.Icc_self, Finset.sum_singleton, e, div_self hp.ne']
      linarith
    | succ N hN ih =>
      intro hNm
      rw [Finset.sum_Icc_succ_top (by omega)]
      have ih' := ih (by omega)
      have hs := oe5_CC_pos π m hpos le_rfl hN (by omega)
      have hstep : OrderedExperts.massCC π 1 (N + 1) = OrderedExperts.massCC π 1 N + π (N + 1) := by
        unfold OrderedExperts.massCC; rw [Finset.sum_Icc_succ_top (by omega)]
      have hp1 : 0 < π (N + 1) := hpos (N + 1) (by simp only [Finset.mem_Icc]; omega)
      have hli := oe5_log_ineq hs (show OrderedExperts.massCC π 1 N ≤
        OrderedExperts.massCC π 1 (N + 1) by rw [hstep]; linarith)
      have e : (OrderedExperts.massCC π 1 (N + 1) - OrderedExperts.massCC π 1 N) /
          OrderedExperts.massCC π 1 (N + 1) = π (N + 1) / OrderedExperts.massCC π 1 (N + 1) := by
        rw [hstep]; ring_nf
      rw [e] at hli
      linarith
  exact main m hm le_rfl

lemma oe5_diff (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    |g b - g a| ≤ ∑ r ∈ Ioc a b, |g r - g (r - 1)| := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab]
    simp only [Nat.add_sub_cancel]
    calc |g (b + 1) - g a| = |(g b - g a) + (g (b + 1) - g b)| := by ring_nf
      _ ≤ |g b - g a| + |g (b + 1) - g b| := abs_add_le _ _
      _ ≤ _ := by linarith

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ξ : ℝ) (π g : ℕ → ℝ), OrderedExperts.IsFloored m ξ π →
      ∑ a ∈ Icc 1 m, g a ^ 2 * (π a / OrderedExperts.massCC π 1 a) +
          ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m,
            (g b - g a) ^ 2 * (π a * π b /
              (OrderedExperts.massOC π a b * OrderedExperts.massCC π a b)) ≤
        C * OrderedExperts.bigLambda m ξ *
          (|g 1| + ∑ j ∈ Icc 2 m, |g j - g (j - 1)|) ^ 2 := by
  refine ⟨3, by norm_num, ?_⟩
  intro m ξ π g ⟨hξ0, hξ1, hfloor, hsum⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hsum
    · exact h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : ∀ j ∈ Icc 1 m, 0 < π j := fun j hj =>
    lt_of_lt_of_le (div_pos hξ0 hmpos) (hfloor j hj)
  set TV := ∑ j ∈ Icc 2 m, |g j - g (j - 1)| with hTV
  set V := |g 1| + TV with hV
  set ℓ := Real.log (m / ξ) with hℓ
  have hTV0 : 0 ≤ TV := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hV0 : 0 ≤ V := by positivity
  have hℓ0 : 0 ≤ ℓ := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hξ0]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hΛ : OrderedExperts.bigLambda m ξ = 1 + ℓ := rfl
  -- -log π j ≤ ℓ
  have hlogπ : ∀ j ∈ Icc 1 m, -Real.log (π j) ≤ ℓ := by
    intro j hj
    have h1 := Real.log_le_log (div_pos hξ0 hmpos) (hfloor j hj)
    have h2 : Real.log (ξ / m) = -ℓ := by
      rw [hℓ, ← Real.log_inv, inv_div]
    linarith
  -- partial masses ≤ 1
  have hCC1 : ∀ r, r ≤ m → OrderedExperts.massCC π 1 r ≤ 1 := by
    intro r hr
    rw [← hsum]; unfold OrderedExperts.massCC
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i; simp only [Finset.mem_Icc]; omega
    · intro i hi _; exact (hpos i hi).le
  -- increments bounded by TV
  have hD : ∀ a b, 1 ≤ a → a ≤ b → b ≤ m → ∑ r ∈ Ioc a b, |g r - g (r - 1)| ≤ TV := by
    intro a b ha hab hbm
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    · intro _ _ _; exact abs_nonneg _
  have hgV : ∀ a ∈ Icc 1 m, |g a| ≤ V := by
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have h1 := oe5_diff g ha.1
    have h2 := hD 1 a le_rfl ha.1 ha.2
    have h3 : |g a| ≤ |g 1| + |g a - g 1| := by
      calc |g a| = |g 1 + (g a - g 1)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  -- anchor term
  have hA : ∑ a ∈ Icc 1 m, g a ^ 2 * (π a / OrderedExperts.massCC π 1 a) ≤ V ^ 2 * (1 + ℓ) := by
    calc _ ≤ ∑ a ∈ Icc 1 m, V ^ 2 * (π a / OrderedExperts.massCC π 1 a) := by
          apply Finset.sum_le_sum
          intro a ha
          have hq : 0 ≤ π a / OrderedExperts.massCC π 1 a := by
            have := oe5_CC_pos π m hpos le_rfl (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
            have := hpos a ha
            positivity
          apply mul_le_mul_of_nonneg_right _ hq
          rw [sq_le_sq, abs_of_nonneg hV0]; exact hgV a ha
      _ = V ^ 2 * ∑ a ∈ Icc 1 m, π a / OrderedExperts.massCC π 1 a := by rw [Finset.mul_sum]
      _ ≤ V ^ 2 * (1 + ℓ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := oe5_anchor π m hpos hm
          have h2 : Real.log (OrderedExperts.massCC π 1 m) = 0 := by
            unfold OrderedExperts.massCC; rw [hsum, Real.log_one]
          have h3 := hlogπ 1 (by simp only [Finset.mem_Icc]; omega)
          linarith
  -- interval term
  set w : ℕ → ℕ → ℝ := fun a b =>
    π a * π b / (OrderedExperts.massOC π a b * OrderedExperts.massCC π a b) with hw
  have hw0 : ∀ a b, 1 ≤ a → a < b → b ≤ m → 0 ≤ w a b := by
    intro a b ha hab hbm
    have h1 := hpos a (by simp only [Finset.mem_Icc]; omega)
    have h2 := hpos b (by simp only [Finset.mem_Icc]; omega)
    have h3 := oe5_CC_pos π m hpos ha hab.le hbm
    have h4 : 0 < OrderedExperts.massOC π a b := by
      rw [oe5_OC_eq]; exact oe5_CC_pos π m hpos (by omega) hab hbm
    simp only [hw]; positivity
  have hI : ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m, (g b - g a) ^ 2 * w a b ≤ V * TV * (2 * ℓ) := by
    calc _ ≤ ∑ a ∈ Icc 1 m, ∑ b ∈ Ioc a m, ∑ r ∈ Ioc a b, V * |g r - g (r - 1)| * w a b := by
          apply Finset.sum_le_sum; intro a ha
          apply Finset.sum_le_sum; intro b hb
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha hb
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_right _ (hw0 a b ha.1 hb.1 hb.2)
          have h1 := oe5_diff g hb.1.le
          have h2 := hD a b ha.1 hb.1.le hb.2
          have h3 : |g b - g a| ≤ V := by linarith [abs_nonneg (g 1)]
          calc (g b - g a) ^ 2 = |g b - g a| * |g b - g a| := by rw [abs_mul_abs_self, sq]
            _ ≤ V * ∑ r ∈ Ioc a b, |g r - g (r - 1)| :=
                mul_le_mul h3 h1 (abs_nonneg _) hV0
      _ = ∑ a ∈ Icc 1 m, ∑ r ∈ Ioc a m, ∑ b ∈ Icc r m, V * |g r - g (r - 1)| * w a b := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_comm'
          intro b r
          simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      _ = ∑ r ∈ Icc 2 m, ∑ a ∈ Ico 1 r, ∑ b ∈ Icc r m, V * |g r - g (r - 1)| * w a b := by
          apply Finset.sum_comm'
          intro a r
          simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_Ico]; omega
      _ = ∑ r ∈ Icc 2 m, V * |g r - g (r - 1)| * ∑ a ∈ Ico 1 r, ∑ b ∈ Icc r m, w a b := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
      _ ≤ ∑ r ∈ Icc 2 m, V * |g r - g (r - 1)| * (2 * ℓ) := by
          apply Finset.sum_le_sum; intro r hr
          simp only [Finset.mem_Icc] at hr
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := oe5_outer π m hpos hr.1 hr.2
          have h2 := hCC1 r hr.2
          have h3 := Real.log_nonpos (oe5_CC_pos π m hpos le_rfl (by omega) hr.2).le h2
          have h4 := hlogπ r (by simp only [Finset.mem_Icc]; omega)
          simp only [hw]
          linarith
      _ = V * TV * (2 * ℓ) := by
          rw [hTV, Finset.mul_sum, Finset.sum_mul]
  have hTVV : TV ≤ V := by rw [hV]; linarith [abs_nonneg (g 1)]
  rw [hΛ]
  have : V * TV * (2 * ℓ) ≤ V ^ 2 * (2 * ℓ) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [sq]; exact mul_le_mul_of_nonneg_left hTVV hV0
  simp only [hw] at hI
  nlinarith
