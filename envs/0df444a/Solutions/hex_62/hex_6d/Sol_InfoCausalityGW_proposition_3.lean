-- Prove2me | solution 1 for InfoCausalityGW.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:54:45.609171+00:00
-- url     : https://prove2.me/submissions/3eaac35f-43a7-41de-852e-ec415ae1245c

import Mathlib
import Definitions.hex_4e.hex_93.Def_InfoCausalityGW_Contraction
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace ZC

open Real

noncomputable def eta (c t : ℝ) : ℝ := log (1 - t * c) / log (1 - c)

noncomputable def Din (c x : ℝ) : ℝ :=
  -negMulLog (1 - x) - (1 - x) * log (1 - c) - negMulLog x - x * log c

noncomputable def Dout (c t x : ℝ) : ℝ :=
  -negMulLog (1 - t * x) - (1 - t * x) * log (1 - t * c) - t * negMulLog x - t * x * log c

noncomputable def F (c t x : ℝ) : ℝ := eta c t * Din c x - Dout c t x

noncomputable def F1 (c t x : ℝ) : ℝ :=
  eta c t * (log x - log (1 - x) - log c + log (1 - c)) -
    t * (log x - log (1 - t * x) - log c + log (1 - t * c))

noncomputable def F2 (c t x : ℝ) : ℝ :=
  eta c t * (1 / x + 1 / (1 - x)) - t * (1 / x + t / (1 - t * x))

lemma continuous_F (c t : ℝ) : Continuous (F c t) := by
  unfold F Din Dout
  fun_prop

lemma hasDerivAt_F (c t x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    HasDerivAt (F c t) (F1 c t x) x := by
  have h1x : (1 - x) ≠ 0 := by linarith
  have htx : (1 - t * x) ≠ 0 := by nlinarith
  have hx : x ≠ 0 := hx0.ne'
  have d1 : HasDerivAt (fun x => negMulLog (1 - x)) ((-log (1 - x) - 1) * (-1)) x := by
    have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    exact (hasDerivAt_negMulLog h1x).comp x h
  have d2 : HasDerivAt (fun x => negMulLog (1 - t * x)) ((-log (1 - t * x) - 1) * (-t)) x := by
    have h : HasDerivAt (fun x : ℝ => 1 - t * x) (-t) x := by
      simpa using ((hasDerivAt_id x).const_mul t).const_sub 1
    exact (hasDerivAt_negMulLog htx).comp x h
  have d3 : HasDerivAt negMulLog (-log x - 1) x := hasDerivAt_negMulLog hx
  have hDin : HasDerivAt (Din c) (-((-log (1 - x) - 1) * (-1)) - (-1) * log (1 - c) -
      (-log x - 1) - 1 * log c) x := by
    unfold Din
    have e1 : HasDerivAt (fun x => (1 - x) * log (1 - c)) ((-1) * log (1 - c)) x := by
      have := ((hasDerivAt_id x).const_sub 1).mul_const (log (1 - c))
      simpa using this
    have e2 : HasDerivAt (fun x => x * log c) (1 * log c) x := by
      have := (hasDerivAt_id x).mul_const (log c)
      simpa using this
    exact ((d1.neg.sub e1).sub d3).sub e2
  have hDout : HasDerivAt (Dout c t) (-((-log (1 - t * x) - 1) * (-t)) - (-t) * log (1 - t * c) -
      t * (-log x - 1) - t * log c) x := by
    unfold Dout
    have e1 : HasDerivAt (fun x => (1 - t * x) * log (1 - t * c)) ((-t) * log (1 - t * c)) x := by
      have := (((hasDerivAt_id x).const_mul t).const_sub 1).mul_const (log (1 - t * c))
      simpa using this
    have e2 : HasDerivAt (fun x => t * negMulLog x) (t * (-log x - 1)) x := d3.const_mul t
    have e3 : HasDerivAt (fun x => t * x * log c) (t * log c) x := by
      have := ((hasDerivAt_id x).const_mul t).mul_const (log c)
      simpa using this
    exact ((d2.neg.sub e1).sub e2).sub e3
  have h := (hDin.const_mul (eta c t)).sub hDout
  exact h.congr_deriv (by unfold F1; ring)

lemma hasDerivAt_F1 (c t x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    HasDerivAt (F1 c t) (F2 c t x) x := by
  have h1x : (1 - x) ≠ 0 := by linarith
  have htx : (1 - t * x) ≠ 0 := by nlinarith
  have hx : x ≠ 0 := hx0.ne'
  have l1 : HasDerivAt log x⁻¹ x := hasDerivAt_log hx
  have l2 : HasDerivAt (fun x => log (1 - x)) ((1 - x)⁻¹ * (-1)) x := by
    have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    exact (hasDerivAt_log h1x).comp x h
  have l3 : HasDerivAt (fun x => log (1 - t * x)) ((1 - t * x)⁻¹ * (-t)) x := by
    have h : HasDerivAt (fun x : ℝ => 1 - t * x) (-t) x := by
      simpa using ((hasDerivAt_id x).const_mul t).const_sub 1
    exact (hasDerivAt_log htx).comp x h
  have A1 : HasDerivAt (fun x => log x - log (1 - x) - log c + log (1 - c))
      (x⁻¹ - (1 - x)⁻¹ * (-1)) x := by
    have := ((l1.sub l2).sub_const (log c)).add_const (log (1 - c))
    simpa using this
  have A2 : HasDerivAt (fun x => log x - log (1 - t * x) - log c + log (1 - t * c))
      (x⁻¹ - (1 - t * x)⁻¹ * (-t)) x := by
    have := ((l1.sub l3).sub_const (log c)).add_const (log (1 - t * c))
    simpa using this
  have h := (A1.const_mul (eta c t)).sub (A2.const_mul t)
  exact h.congr_deriv (by unfold F2; field_simp; ring)

lemma F2_eq (c t x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    F2 c t x = ((eta c t - t) + x * t * (1 - eta c t)) / (x * (1 - x) * (1 - t * x)) := by
  have h1x : (1 - x) ≠ 0 := by linarith
  have htx : (1 - t * x) ≠ 0 := by nlinarith
  have hx : x ≠ 0 := hx0.ne'
  have htx' : (1 - x * t) ≠ 0 := by rw [mul_comm]; exact htx
  unfold F2
  field_simp
  ring

lemma eta_le (c t : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    eta c t ≤ t := by
  have hl : log (1 - c) < 0 := log_neg (by linarith) (by linarith)
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 - c) ∈ Set.Ioi 0 by simp; linarith) (show (0:ℝ) ≤ 1 - t by linarith) ht0.le
    (show (1 - t) + t = 1 by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hconc
  have h2 : (1 - t) * 1 + t * (1 - c) = 1 - t * c := by ring
  rw [h2] at hconc
  unfold eta
  rw [div_le_iff_of_neg hl]
  linarith

lemma eta_N (c t : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t * (1 - c) ≤ eta c t * (1 - t * c) := by
  have hl : log (1 - c) < 0 := log_neg (by linarith) (by linarith)
  have hconc := concaveOn_negMulLog.2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 - c) ∈ Set.Ici 0 by simp; linarith) (show (0:ℝ) ≤ 1 - t by linarith) ht0.le
    (show (1 - t) + t = 1 by ring)
  simp only [smul_eq_mul, negMulLog_one, mul_zero, zero_add] at hconc
  have h2 : (1 - t) * 1 + t * (1 - c) = 1 - t * c := by ring
  rw [h2] at hconc
  unfold negMulLog at hconc
  unfold eta
  rw [div_mul_eq_mul_div, le_div_iff_of_neg hl]
  nlinarith

lemma eta_pos (c t : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 < eta c t := by
  have hl : log (1 - c) < 0 := log_neg (by linarith) (by linarith)
  have hl2 : log (1 - t * c) < 0 := log_neg (by nlinarith) (by nlinarith)
  unfold eta
  exact div_pos_of_neg_of_neg hl2 hl

lemma F_zero (c t : ℝ) (hc0 : 0 < c) (hc1 : c < 1) : F c t 0 = 0 := by
  have hl : log (1 - c) ≠ 0 := (log_neg (by linarith) (by linarith)).ne
  unfold F Din Dout eta
  simp only [sub_zero, mul_zero, negMulLog_one, negMulLog_zero, neg_zero, zero_sub, one_mul,
    sub_self]
  field_simp
  ring

lemma F_c (c t : ℝ) (hc0 : 0 < c) (hc1 : c < 1) : F c t c = 0 := by
  unfold F Din Dout negMulLog
  ring

lemma F1_c (c t : ℝ) : F1 c t c = 0 := by
  unfold F1
  ring

theorem F_nonneg (c t x : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ F c t x := by
  have hηt := eta_le c t hc0 hc1 ht0 ht1.le
  have hN := eta_N c t hc0 hc1 ht0 ht1.le
  have hη0 := eta_pos c t hc0 hc1 ht0 ht1.le
  set η := eta c t with hη
  have hη1 : η < 1 := lt_of_le_of_lt hηt ht1
  have hden : 0 < t * (1 - η) := mul_pos ht0 (by linarith)
  set x0 := max 0 ((t - η) / (t * (1 - η))) with hx0def
  have hx0nn : 0 ≤ x0 := le_max_left _ _
  have hx0c : x0 ≤ c := by
    apply max_le hc0.le
    rw [div_le_iff₀ hden]
    nlinarith
  -- sign of the numerator
  have hNneg : ∀ y, 0 < y → y ≤ x0 → (η - t) + y * t * (1 - η) ≤ 0 := by
    intro y hy hyx
    have hx0pos : 0 < x0 := lt_of_lt_of_le hy hyx
    have hx0eq : x0 = (t - η) / (t * (1 - η)) := by
      rcases le_total 0 ((t - η) / (t * (1 - η))) with h | h
      · rw [hx0def, max_eq_right h]
      · rw [hx0def, max_eq_left h] at hx0pos
        exact absurd hx0pos (lt_irrefl 0)
    rw [hx0eq, le_div_iff₀ hden] at hyx
    nlinarith
  have hNpos : ∀ y, x0 ≤ y → 0 ≤ (η - t) + y * t * (1 - η) := by
    intro y hyx
    have h1 : (t - η) / (t * (1 - η)) ≤ y := le_trans (le_max_right _ _) hyx
    rw [div_le_iff₀ hden] at h1
    nlinarith
  have hF2sign : ∀ y, 0 < y → y < 1 →
      F2 c t y = ((η - t) + y * t * (1 - η)) / (y * (1 - y) * (1 - t * y)) := by
    intro y hy0 hy1
    exact F2_eq c t y hy0 hy1 ht0 ht1.le
  have hdenpos : ∀ y, 0 < y → y < 1 → 0 < y * (1 - y) * (1 - t * y) := by
    intro y hy0 hy1
    have : 0 < 1 - t * y := by nlinarith
    positivity
  -- convexity on [x0, 1]
  have hconv : ConvexOn ℝ (Set.Icc x0 1) (F c t) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc x0 1) (continuous_F c t).continuousOn
      (f' := F1 c t) (f'' := F2 c t)
    · intro y hy
      rw [interior_Icc] at hy
      exact (hasDerivAt_F c t y (by linarith [hy.1]) hy.2 ht0 ht1.le).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hasDerivAt_F1 c t y (by linarith [hy.1]) hy.2 ht0 ht1.le).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy0 : 0 < y := by linarith [hy.1]
      rw [hF2sign y hy0 hy.2]
      exact div_nonneg (hNpos y hy.1.le) (hdenpos y hy0 hy.2).le
  -- concavity on [0, x0]
  have hconc : ConcaveOn ℝ (Set.Icc 0 x0) (F c t) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 x0) (continuous_F c t).continuousOn
      (f' := F1 c t) (f'' := F2 c t)
    · intro y hy
      rw [interior_Icc] at hy
      exact (hasDerivAt_F c t y hy.1 (by linarith [hy.2]) ht0 ht1.le).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hasDerivAt_F1 c t y hy.1 (by linarith [hy.2]) ht0 ht1.le).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy1 : y < 1 := by linarith [hy.2]
      rw [hF2sign y hy.1 hy1]
      exact div_nonpos_of_nonpos_of_nonneg (hNneg y hy.1 hy.2.le) (hdenpos y hy.1 hy1).le
  -- F ≥ 0 on [x0, 1]
  have hcderiv : HasDerivAt (F c t) 0 c := by
    have := hasDerivAt_F c t c hc0 hc1 ht0 ht1.le
    rwa [F1_c] at this
  have hright : ∀ y, x0 ≤ y → y ≤ 1 → 0 ≤ F c t y := by
    intro y hy0 hy1
    rcases lt_trichotomy y c with h | h | h
    · have := hconv.slope_le_of_hasDerivAt ⟨hy0, hy1⟩ ⟨hx0c, hc1.le⟩ h hcderiv
      rw [slope_def_field, F_c c t hc0 hc1] at this
      have hpos : 0 < c - y := by linarith
      rw [div_le_iff₀ hpos] at this
      linarith
    · rw [h, F_c c t hc0 hc1]
    · have := hconv.le_slope_of_hasDerivAt ⟨hx0c, hc1.le⟩ ⟨hy0, hy1⟩ h hcderiv
      rw [slope_def_field, F_c c t hc0 hc1] at this
      have hpos : 0 < y - c := by linarith
      rw [le_div_iff₀ hpos] at this
      linarith
  rcases le_or_gt x0 x with h | h
  · exact hright x h hx1
  · -- x ∈ [0, x0): concavity with endpoints 0 and x0
    have hx0pos : 0 < x0 := lt_of_le_of_lt hx0 h
    have hFx0 : 0 ≤ F c t x0 := hright x0 le_rfl (by linarith)
    have hF0 : F c t 0 = 0 := F_zero c t hc0 hc1
    have key := hconc.2 (show (0:ℝ) ∈ Set.Icc 0 x0 from ⟨le_rfl, hx0nn⟩)
      (show x0 ∈ Set.Icc 0 x0 from ⟨hx0nn, le_rfl⟩)
      (show (0:ℝ) ≤ 1 - x / x0 by rw [sub_nonneg, div_le_one hx0pos]; exact h.le)
      (show (0:ℝ) ≤ x / x0 from div_nonneg hx0 hx0nn)
      (show (1 - x / x0) + x / x0 = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at key
    have hxe : x / x0 * x0 = x := by field_simp
    rw [hxe, hF0, mul_zero, zero_add] at key
    have : 0 ≤ x / x0 * F c t x0 := mul_nonneg (div_nonneg hx0 hx0nn) hFx0
    linarith

lemma term_eq (y P : ℝ) (hy : 0 ≤ y) (hP : 0 < P) :
    y * logb 2 (y / P) = (-negMulLog y - y * log P) / log 2 := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  · rw [logb, log_div hy'.ne' hP.ne', negMulLog]
    ring

/-- The binary Z-channel: input `0` is transmitted without error, input `1` is mapped to `0`
with probability `δ`. Rows index the output `b`, columns the input `a`. -/
noncomputable def Zm (δ : ℝ) (b a : Fin 2) : ℝ :=
  if b = 0 then (if a = 0 then 1 else δ) else (if a = 0 then 0 else 1 - δ)

noncomputable def pref (q : ℝ) (a : Fin 2) : ℝ := if a = 0 then q else 1 - q

theorem zchan (q δ : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (w : Fin 2 → ℝ) (hw : IsProbVec w) :
    klDiv (applyChan (Zm δ) w) (applyChan (Zm δ) (pref q)) ≤
      (logb 2 (q + δ * (1 - q)) / logb 2 q) * klDiv w (pref q) := by
  obtain ⟨hwnn, hwsum⟩ := hw
  rw [Fin.sum_univ_two] at hwsum
  have hw0 : w 0 = 1 - w 1 := by linarith
  have hx0 : 0 ≤ w 1 := hwnn 1
  have hx1 : w 1 ≤ 1 := by linarith [hwnn 0]
  set x := w 1 with hx
  set c := 1 - q with hc
  set t := 1 - δ with ht
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hF := F_nonneg c t x hc0 hc1 ht0 ht1 hx0 hx1
  -- explicit forms
  have e1 : applyChan (Zm δ) w 0 = 1 - t * x := by
    simp only [applyChan, Fin.sum_univ_two, Zm]; simp; rw [hw0]; ring
  have e2 : applyChan (Zm δ) w 1 = t * x := by
    simp only [applyChan, Fin.sum_univ_two, Zm]; simp; ring
  have e3 : applyChan (Zm δ) (pref q) 0 = 1 - t * c := by
    simp only [applyChan, Fin.sum_univ_two, Zm, pref]; simp; ring
  have e4 : applyChan (Zm δ) (pref q) 1 = t * c := by
    simp only [applyChan, Fin.sum_univ_two, Zm, pref]; simp; ring
  have hη : logb 2 (q + δ * (1 - q)) / logb 2 q = eta c t := by
    unfold eta logb
    have : q + δ * (1 - q) = 1 - t * c := by rw [hc, ht]; ring
    rw [this, show q = 1 - c by rw [hc]; ring]
    field_simp
  have htx : 0 ≤ t * x := mul_nonneg ht0.le hx0
  have h1tx : 0 ≤ 1 - t * x := by nlinarith
  have htc : 0 < t * c := mul_pos ht0 hc0
  have h1tc : 0 < 1 - t * c := by nlinarith
  have hLHS : klDiv (applyChan (Zm δ) w) (applyChan (Zm δ) (pref q)) = Dout c t x / log 2 := by
    unfold klDiv
    rw [Fin.sum_univ_two, e1, e2, e3, e4, term_eq _ _ h1tx h1tc, term_eq _ _ htx htc]
    unfold Dout
    rcases hx0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have hlog : log (t * x) = log t + log x := log_mul ht0.ne' h0.ne'
      have hlog' : log (t * c) = log t + log c := log_mul ht0.ne' hc0.ne'
      unfold negMulLog
      rw [hlog, hlog']
      field_simp
      ring
  have hRHS : klDiv w (pref q) = Din c x / log 2 := by
    unfold klDiv
    rw [Fin.sum_univ_two]
    simp only [pref, if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
    rw [hw0, term_eq _ _ (by linarith) hq0, term_eq _ _ hx0 (by linarith)]
    unfold Din
    rw [show q = 1 - c by rw [hc]; ring, show 1 - (1 - c) = c by ring]
    field_simp
    ring
  rw [hLHS, hRHS, hη]
  unfold F at hF
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

lemma kl_relabel (W : Fin 2 → Fin 2 → ℝ) (σ τ : Equiv.Perm (Fin 2)) (δ q : ℝ) (p : Fin 2 → ℝ)
    (hW : ∀ b a, W b a = Zm δ (τ b) (σ a)) (hp : ∀ a, p a = pref q (σ a)) (w : Fin 2 → ℝ) :
    klDiv (applyChan W w) (applyChan W p) =
        klDiv (applyChan (Zm δ) (w ∘ σ.symm)) (applyChan (Zm δ) (pref q)) ∧
      klDiv w p = klDiv (w ∘ σ.symm) (pref q) := by
  have hA : ∀ v : Fin 2 → ℝ, ∀ b, applyChan W v b = applyChan (Zm δ) (v ∘ σ.symm) (τ b) := by
    intro v b
    unfold applyChan
    simp only [hW]
    rw [← Equiv.sum_comp σ (fun a' => Zm δ (τ b) a' * (v ∘ σ.symm) a')]
    simp [Function.comp]
  have hp' : p ∘ σ.symm = pref q := by
    funext a
    simp [hp]
  constructor
  · unfold klDiv
    simp only [hA, ← hp']
    exact Equiv.sum_comp τ (fun b => applyChan (Zm δ) (w ∘ σ.symm) b *
      logb 2 (applyChan (Zm δ) (w ∘ σ.symm) b / applyChan (Zm δ) (p ∘ σ.symm) b))
  · unfold klDiv
    rw [← hp']
    rw [← Equiv.sum_comp σ.symm (fun a => w a * logb 2 (w a / p a))]
    rfl

theorem zchan_gen (W : Fin 2 → Fin 2 → ℝ) (σ τ : Equiv.Perm (Fin 2)) (δ q : ℝ) (p : Fin 2 → ℝ)
    (hW : ∀ b a, W b a = Zm δ (τ b) (σ a)) (hp : ∀ a, p a = pref q (σ a))
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (w : Fin 2 → ℝ) (hw : IsProbVec w) :
    klDiv (applyChan W w) (applyChan W p) ≤
      (logb 2 (q + δ * (1 - q)) / logb 2 q) * klDiv w p := by
  obtain ⟨h1, h2⟩ := kl_relabel W σ τ δ q p hW hp w
  rw [h1, h2]
  apply zchan q δ hq0 hq1 hδ0 hδ1
  refine ⟨fun a => hw.1 _, ?_⟩
  rw [← hw.2]
  exact Equiv.sum_comp σ.symm w

section PL

lemma Plam_vals (lam : ℝ) :
    (∀ a b, Plam lam a b 0 0 = row4 ((3 + lam) / 12) 0 (1 - 2 * ((3 + lam) / 12)) ((3 + lam) / 12) a b) ∧
    (∀ a b, Plam lam a b 0 1 = row4 ((3 + lam) / 12) 0 (1 - 2 * ((3 + lam) / 12)) ((3 + lam) / 12) a b) ∧
    (∀ a b, Plam lam a b 1 0 = row4 ((3 + lam) / 12) 0 (1 - 2 * ((3 + lam) / 12)) ((3 + lam) / 12) a b) ∧
    (∀ a b, Plam lam a b 1 1 = row4 ((3 + lam) / 12) 0 (1 - 2 * ((3 + lam) / 12)) ((3 + lam) / 12) a b) ∧
    (∀ a b, Plam lam a b 0 2 = row4 0 ((3 + lam) / 12) (1 / 2) (1 / 2 - (3 + lam) / 12) a b) ∧
    (∀ a b, Plam lam a b 1 2 = row4 ((3 + lam) / 12) 0 (1 / 2 - (3 + lam) / 12) (1 / 2) a b) ∧
    (∀ a b, Plam lam a b 2 0 = row4 (1 / 2 - (3 + lam) / 12) ((3 + lam) / 12) (1 / 2) 0 a b) ∧
    (∀ a b, Plam lam a b 2 1 = row4 (1 / 2) 0 (1 / 2 - (3 + lam) / 12) ((3 + lam) / 12) a b) ∧
    (∀ a b, Plam lam a b 2 2 = row4 (1 / 4) (1 / 4) (1 / 4) (1 / 4) a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a b <;> simp [Plam]

lemma row4_vals (p00 p01 p10 p11 : ℝ) :
    row4 p00 p01 p10 p11 0 0 = p00 ∧ row4 p00 p01 p10 p11 0 1 = p01 ∧
      row4 p00 p01 p10 p11 1 0 = p10 ∧ row4 p00 p01 p10 p11 1 1 = p11 := by
  simp [row4]

lemma Plam_NS (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : IsNonSignaling (Plam lam) := by
  obtain ⟨v00, v01, v10, v11, v02, v12, v20, v21, v22⟩ := Plam_vals lam
  have hq0 : 1 / 4 ≤ (3 + lam) / 12 := by linarith
  have hq1 : (3 + lam) / 12 ≤ 1 / 3 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y
    fin_cases x <;> fin_cases y <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v00, v01, v10, v11, v02, v12, v20,
        v21, v22] <;>
      fin_cases a <;> fin_cases b <;> simp [row4] <;> linarith
  · intro x y
    fin_cases x <;> fin_cases y <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v00, v01, v10, v11, v02, v12, v20,
        v21, v22] <;>
      simp [Fin.sum_univ_two, row4] <;> ring
  · intro b x x' y
    fin_cases x <;> fin_cases x' <;> fin_cases y <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v00, v01, v10, v11, v02, v12, v20,
        v21, v22] <;>
      fin_cases b <;> simp [Fin.sum_univ_two, row4] <;> ring
  · intro a x y y'
    fin_cases x <;> fin_cases y <;> fin_cases y' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v00, v01, v10, v11, v02, v12, v20,
        v21, v22] <;>
      fin_cases a <;> simp [Fin.sum_univ_two, row4] <;> ring

end PL

section PL2

lemma margA_Plam (lam : ℝ) (a : Fin 2) (x : Fin 3) :
    margA (Plam lam) a x =
      if x = 2 then 1 / 2 else (if a = 0 then (3 + lam) / 12 else 1 - (3 + lam) / 12) := by
  obtain ⟨v00, v01, v10, v11, v02, v12, v20, v21, v22⟩ := Plam_vals lam
  unfold margA
  simp only [Fintype.card_fin, Fin.sum_univ_three, Fin.sum_univ_two]
  fin_cases x <;> fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v00, v01, v10, v11, v02, v12, v20,
      v21, v22] <;> simp [row4] <;> ring

noncomputable def etaP (lam : ℝ) (x y : Fin 3) : ℝ :=
  if x = 2 then (if y = 2 then 0 else logb 2 (1 - (3 + lam) / 12) / logb 2 (1 / 2))
  else (if y = 2 then logb 2 (1 / 2) / logb 2 ((3 + lam) / 12)
    else logb 2 (1 - (3 + lam) / 12) / logb 2 ((3 + lam) / 12))

lemma sqrt3_bounds : (1.73 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.74 := by
  constructor
  · rw [show (1.73 : ℝ) = Real.sqrt (1.73 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (1.74 : ℝ) = Real.sqrt (1.74 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma etaP_nonneg (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x y : Fin 3) : 0 ≤ etaP lam x y := by
  have hq0 : 0 < (3 + lam) / 12 := by linarith
  have hq1 : (3 + lam) / 12 < 1 := by linarith
  have l1 : logb 2 (1 - (3 + lam) / 12) < 0 := logb_neg (by norm_num) (by linarith) (by linarith)
  have l2 : logb 2 ((3 + lam) / 12) < 0 := logb_neg (by norm_num) hq0 hq1
  have l3 : logb 2 (1 / 2) < 0 := logb_neg (by norm_num) (by norm_num) (by norm_num)
  unfold etaP
  split_ifs
  · exact le_rfl
  · exact (div_pos_of_neg_of_neg l1 l3).le
  · exact (div_pos_of_neg_of_neg l3 l2).le
  · exact (div_pos_of_neg_of_neg l1 l2).le

lemma etaP_rows (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 21 - 12 * Real.sqrt 3) (x : Fin 3) :
    ∑ y, etaP lam x y ≤ 1 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  set q := (3 + lam) / 12 with hq
  have hq0 : 1 / 4 ≤ q := by rw [hq]; linarith
  have hq2 : q ≤ 2 - Real.sqrt 3 := by rw [hq]; linarith
  have hq1 : q < 1 := by linarith
  have l1 : log (1 - q) < 0 := log_neg (by linarith) (by linarith)
  have l2 : log q < 0 := log_neg (by linarith) hq1
  have l3 : log (1 / 2 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [Fin.sum_univ_three]
  fin_cases x
  · -- 2α + β ≤ 1
    simp only [etaP, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, show ((0 : Fin 3) = 2) = False by
      decide, if_false, show ((1 : Fin 3) = 2) = False by decide, if_true]
    simp only [logb]
    rw [← hq]
    have key : log q ≤ 2 * log (1 - q) + log (1 / 2) := by
      rw [← log_rpow (by linarith), ← log_mul (by positivity) (by norm_num)]
      apply log_le_log (by linarith)
      have : (2 - q) ^ 2 ≥ 3 := by
        have h3 : Real.sqrt 3 ≤ 2 - q := by linarith
        have := mul_self_le_mul_self (Real.sqrt_nonneg 3) h3
        rw [Real.mul_self_sqrt (by norm_num)] at this
        nlinarith
      rw [show (1 - q) ^ (2 : ℝ) = (1 - q) ^ 2 by norm_cast]
      nlinarith
    have e : log (1 - q) / log 2 / (log q / log 2) + log (1 - q) / log 2 / (log q / log 2) +
        log (1 / 2) / log 2 / (log q / log 2) = (2 * log (1 - q) + log (1 / 2)) / log q := by
      field_simp
      ring
    rw [e, div_le_one_of_neg l2]
    exact key
  · simp only [etaP, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, show ((1 : Fin 3) = 2) = False by
      decide, if_false, show ((0 : Fin 3) = 2) = False by decide, if_true]
    simp only [logb]
    rw [← hq]
    have key : log q ≤ 2 * log (1 - q) + log (1 / 2) := by
      rw [← log_rpow (by linarith), ← log_mul (by positivity) (by norm_num)]
      apply log_le_log (by linarith)
      have : (2 - q) ^ 2 ≥ 3 := by
        have h3 : Real.sqrt 3 ≤ 2 - q := by linarith
        have := mul_self_le_mul_self (Real.sqrt_nonneg 3) h3
        rw [Real.mul_self_sqrt (by norm_num)] at this
        nlinarith
      rw [show (1 - q) ^ (2 : ℝ) = (1 - q) ^ 2 by norm_cast]
      nlinarith
    have e : log (1 - q) / log 2 / (log q / log 2) + log (1 - q) / log 2 / (log q / log 2) +
        log (1 / 2) / log 2 / (log q / log 2) = (2 * log (1 - q) + log (1 / 2)) / log q := by
      field_simp
      ring
    rw [e, div_le_one_of_neg l2]
    exact key
  · simp only [etaP, Fin.reduceFinMk, Fin.isValue, if_true, show ((0 : Fin 3) = 2) = False by
      decide, show ((1 : Fin 3) = 2) = False by decide, if_false]
    simp only [logb]
    rw [← hq]
    have key : log (1 / 2) ≤ 2 * log (1 - q) := by
      rw [← log_rpow (by linarith)]
      apply log_le_log (by norm_num)
      rw [show (1 - q) ^ (2 : ℝ) = (1 - q) ^ 2 by norm_cast]
      nlinarith
    have e : log (1 - q) / log 2 / (log (1 / 2) / log 2) +
        log (1 - q) / log 2 / (log (1 / 2) / log 2) + 0 = 2 * log (1 - q) / log (1 / 2) := by
      field_simp
      ring
    rw [e, div_le_one_of_neg l3]
    exact key

end PL2

section PL3

lemma case_helper (W : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ) (e : ℝ) (σ τ : Equiv.Perm (Fin 2))
    (δ q : ℝ) (hW : ∀ b a, W b a = Zm δ (τ b) (σ a)) (hp : ∀ a, p a = pref q (σ a))
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (he : e = logb 2 (q + δ * (1 - q)) / logb 2 q) (w : Fin 2 → ℝ) (hw : IsProbVec w) :
    klDiv (applyChan W w) (applyChan W p) ≤ e * klDiv w p := by
  rw [he]
  exact zchan_gen W σ τ δ q p hW hp hq0 hq1 hδ0 hδ1 w hw

theorem contraction_Plam (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 21 - 12 * Real.sqrt 3) :
    ContractionCriterion (Plam lam) := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have hlam1 : lam ≤ 1 := by linarith
  obtain ⟨v00, v01, v10, v11, v02, v12, v20, v21, v22⟩ := Plam_vals lam
  set q := (3 + lam) / 12 with hq
  have hq0 : 1 / 4 ≤ q := by rw [hq]; linarith
  have hq1 : q < 0.27 := by rw [hq]; linarith
  have hq1' : 0 < 1 - q := by linarith
  have hqne : q ≠ 0 := by linarith
  have hq1ne : 1 - q ≠ 0 := by linarith
  refine ⟨Plam_NS lam h0 hlam1, ?_, etaP lam, etaP_nonneg lam h0 hlam1, etaP_rows lam h0 h1, ?_⟩
  · intro a x
    rw [margA_Plam]
    split_ifs <;> linarith
  · intro x y w hw
    have hmA : ∀ a x, margA (Plam lam) a x =
        if x = 2 then 1 / 2 else (if a = 0 then q else 1 - q) := fun a x => margA_Plam lam a x
    fin_cases x <;> fin_cases y
    · -- (0,0)
      refine case_helper _ _ _ (Equiv.refl _) (Equiv.refl _) ((1 - 2 * q) / (1 - q)) q ?_ ?_
        (by linarith) (by linarith) (by apply div_pos <;> linarith)
        (by rw [div_lt_one hq1']; linarith) ?_ w hw
      · intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, v00] <;>
          simp [row4, Zm, hqne, hq1ne] <;> (try field_simp) <;> (try ring)
      · intro a; fin_cases a <;> simp [hmA, pref]
      · rw [show q + (1 - 2 * q) / (1 - q) * (1 - q) = 1 - q by field_simp; ring]
        simp only [etaP]
        norm_num [Fin.ext_iff, hq]
    · -- (0,1)
      refine case_helper _ _ _ (Equiv.refl _) (Equiv.refl _) ((1 - 2 * q) / (1 - q)) q ?_ ?_
        (by linarith) (by linarith) (by apply div_pos <;> linarith)
        (by rw [div_lt_one hq1']; linarith) ?_ w hw
      · intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, v01] <;>
          simp [row4, Zm, hqne, hq1ne] <;> (try field_simp) <;> (try ring)
      · intro a; fin_cases a <;> simp [hmA, pref]
      · rw [show q + (1 - 2 * q) / (1 - q) * (1 - q) = 1 - q by field_simp; ring]
        simp only [etaP]
        norm_num [Fin.ext_iff, hq]
    · -- (0,2)
      refine case_helper _ _ _ (Equiv.refl _) (Equiv.swap 0 1) ((1 / 2 - q) / (1 - q)) q ?_ ?_
        (by linarith) (by linarith) (by apply div_pos <;> linarith)
        (by rw [div_lt_one hq1']; linarith) ?_ w hw
      · intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, v02] <;>
          simp [row4, Zm, Equiv.swap_apply_def, hqne, hq1ne] <;> (try field_simp) <;> (try ring)
      · intro a; fin_cases a <;> simp [hmA, pref]
      · rw [show q + (1 / 2 - q) / (1 - q) * (1 - q) = 1 / 2 by field_simp; ring]
        simp only [etaP]
        norm_num [Fin.ext_iff, hq]
    · -- (1,0)
      refine case_helper _ _ _ (Equiv.refl _) (Equiv.refl _) ((1 - 2 * q) / (1 - q)) q ?_ ?_
        (by linarith) (by linarith) (by apply div_pos <;> linarith)
        (by rw [div_lt_one hq1']; linarith) ?_ w hw
      · intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, v10] <;>
          simp [row4, Zm, hqne, hq1ne] <;> (try field_simp) <;> (try ring)
      · intro a; fin_cases a <;> simp [hmA, pref]
      · rw [show q + (1 - 2 * q) / (1 - q) * (1 - q) = 1 - q by field_simp; ring]
        simp only [etaP]
        norm_num [Fin.ext_iff, hq]
    · -- (1,1)
      refine case_helper _ _ _ (Equiv.refl _) (Equiv.refl _) ((1 - 2 * q) / (1 - q)) q ?_ ?_
        (by linarith) (by linarith) (by apply div_pos <;> linarith)
        (by rw [div_lt_one hq1']; linarith) ?_ w hw
      · intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, v11] <;>
          simp [row4, Zm, hqne, hq1ne] <;> (try field_simp) <;> (try ring)
      · intro a; fin_cases a <;> simp [hmA, pref]
      · rw [show q + (1 - 2 * q) / (1 - q) * (1 - q) = 1 - q by field_simp; ring]
        simp only [etaP]
        norm_num [Fin.ext_iff, hq]
    · -- (1,2)
      refine case_helper _ _ _ (Equiv.refl _) (Equiv.refl _) ((1 / 2 - q) / (1 - q)) q ?_ ?_
        (by linarith) (by linarith) (by apply div_pos <;> linarith)
        (by rw [div_lt_one hq1']; linarith) ?_ w hw
      · intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, v12] <;>
          simp [row4, Zm, hqne, hq1ne] <;> (try field_simp) <;> (try ring)
      · intro a; fin_cases a <;> simp [hmA, pref]
      · rw [show q + (1 / 2 - q) / (1 - q) * (1 - q) = 1 / 2 by field_simp; ring]
        simp only [etaP]
        norm_num [Fin.ext_iff, hq]
    · -- (2,0)
      refine case_helper _ _ _ (Equiv.swap 0 1) (Equiv.refl _) (1 - 2 * q) (1 / 2) ?_ ?_
        (by norm_num) (by norm_num) (by linarith) (by linarith) ?_ w hw
      · intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, v20] <;>
          simp [row4, Zm, Equiv.swap_apply_def] <;> ring
      · intro a; fin_cases a <;> simp [hmA, pref, Equiv.swap_apply_def] <;> norm_num
      · rw [show (1 / 2 : ℝ) + (1 - 2 * q) * (1 - 1 / 2) = 1 - q by ring]
        simp only [etaP]
        norm_num [Fin.ext_iff, hq]
    · -- (2,1)
      refine case_helper _ _ _ (Equiv.refl _) (Equiv.refl _) (1 - 2 * q) (1 / 2) ?_ ?_
        (by norm_num) (by norm_num) (by linarith) (by linarith) ?_ w hw
      · intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, v21] <;>
          simp [row4, Zm] <;> ring
      · intro a; fin_cases a <;> simp [hmA, pref] <;> norm_num
      · rw [show (1 / 2 : ℝ) + (1 - 2 * q) * (1 - 1 / 2) = 1 - q by ring]
        simp only [etaP]
        norm_num [Fin.ext_iff, hq]
    · -- (2,2): constant channel
      show klDiv (applyChan (chanW (Plam lam) 2 2) w)
          (applyChan (chanW (Plam lam) 2 2) (fun a => margA (Plam lam) a 2)) ≤
        etaP lam 2 2 * klDiv w (fun a => margA (Plam lam) a 2)
      have hW : ∀ b a, chanW (Plam lam) 2 2 b a = 1 / 2 := by
        intro b a
        fin_cases b <;> fin_cases a <;>
          simp only [chanW, hmA, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, v22] <;>
          simp [row4] <;> norm_num
      have hsum := hw.2
      rw [Fin.sum_univ_two] at hsum
      have hA : ∀ v : Fin 2 → ℝ, ∀ b, applyChan (chanW (Plam lam) 2 2) v b = (v 0 + v 1) / 2 := by
        intro v b
        simp only [applyChan, hW, Fin.sum_univ_two]
        ring
      have hp : (fun a => margA (Plam lam) a 2) 0 + (fun a => margA (Plam lam) a 2) 1 = 1 := by
        simp [hmA]; norm_num
      have hk : klDiv (applyChan (chanW (Plam lam) 2 2) w)
          (applyChan (chanW (Plam lam) 2 2) (fun a => margA (Plam lam) a 2)) = 0 := by
        unfold klDiv
        simp only [hA, hsum, hp, div_self (show (1:ℝ) / 2 ≠ 0 by norm_num), logb_one, mul_zero,
          Finset.sum_const_zero]
      rw [hk]
      simp [etaP]

end PL3

section QC

open scoped InnerProductSpace

lemma norm_sq_le_of_pos {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T S : H →L[ℂ] H) (hT : T.IsPositive) (hS : S.IsPositive) (hTS : S + T = 1) (ψ : H) :
    ‖T ψ‖ ^ 2 ≤ RCLike.re ⟪ψ, T ψ⟫_ℂ := by
  have hS' : S (T ψ) = T ψ - T (T ψ) := by
    have := congrArg (fun F : H →L[ℂ] H => F (T ψ)) hTS
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at this
    rw [eq_sub_iff_add_eq]
    exact this
  have ha := hT.re_inner_nonneg_left (ψ - T ψ)
  have hb := hS.re_inner_nonneg_left (T ψ)
  rw [hS'] at hb
  simp only [map_sub, inner_sub_left, inner_sub_right] at ha hb
  have e1 : ⟪T (T ψ), ψ⟫_ℂ = ⟪T ψ, T ψ⟫_ℂ := hT.inner_left_eq_inner_right _ _
  have e2 : ⟪T ψ, ψ⟫_ℂ = ⟪ψ, T ψ⟫_ℂ := hT.inner_left_eq_inner_right _ _
  rw [e1, e2] at ha
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  linarith

lemma pos_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T.IsPositive) (ψ : H) (h : RCLike.re ⟪ψ, T ψ⟫_ℂ = 0) : T ψ = 0 := by
  have hT' : 0 ≤ T := (ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT'
  rw [ContinuousLinearMap.star_eq_adjoint] at h ⊢
  simp only [ContinuousLinearMap.mul_apply] at h ⊢
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq (𝕜 := ℂ)] at h
  have hS : S ψ = 0 := by
    have : ‖S ψ‖ = 0 := by
      have := sq_nonneg ‖S ψ‖
      nlinarith [norm_nonneg (S ψ)]
    exact norm_eq_zero.mp this
  rw [hS, map_zero]

lemma prod_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : A.IsPositive) (hB : B.IsPositive) (hc : A * B = B * A) (ψ : H)
    (h : RCLike.re ⟪ψ, A (B ψ)⟫_ℂ = 0) : A (B ψ) = 0 := by
  have hAB : (A * B).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive] at hA hB ⊢
    exact Commute.mul_nonneg hA hB hc
  exact pos_zero (A * B) hAB ψ h

end QC

section QC2

open scoped InnerProductSpace

theorem not_quantum (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) : Plam lam ∉ QuantumCommuting := by
  rintro ⟨H, _, _, _, ψ, A, B, hψ, hApos, hAsum, hBpos, hBsum, hcomm, hP⟩
  obtain ⟨v00, v01, v10, v11, v02, v12, v20, v21, v22⟩ := Plam_vals lam
  set q := (3 + lam) / 12 with hq
  have hA2 : ∀ x : Fin 3, A x 0 + A x 1 = 1 := by
    intro x; have := hAsum x; rwa [Fin.sum_univ_two] at this
  have hB2 : ∀ y : Fin 3, B y 0 + B y 1 = 1 := by
    intro y; have := hBsum y; rwa [Fin.sum_univ_two] at this
  -- one-party expectations
  have hAexp : ∀ x a, RCLike.re ⟪ψ, A x a ψ⟫_ℂ = ∑ b, Plam lam a b x 0 := by
    intro x a
    simp only [hP]
    calc RCLike.re ⟪ψ, A x a ψ⟫_ℂ = RCLike.re ⟪ψ, A x a ((∑ b, B 0 b) ψ)⟫_ℂ := by
          rw [hBsum 0, ContinuousLinearMap.one_apply]
      _ = ∑ b, RCLike.re ⟪ψ, A x a (B 0 b ψ)⟫_ℂ := by
          rw [ContinuousLinearMap.sum_apply, map_sum, inner_sum, map_sum]
  have hBexp : ∀ y b, RCLike.re ⟪ψ, B y b ψ⟫_ℂ = ∑ a, Plam lam a b 0 y := by
    intro y b
    simp only [hP]
    calc RCLike.re ⟪ψ, B y b ψ⟫_ℂ = RCLike.re ⟪ψ, (∑ a, A 0 a) (B y b ψ)⟫_ℂ := by
          rw [hAsum 0, ContinuousLinearMap.one_apply]
      _ = ∑ a, RCLike.re ⟪ψ, A 0 a (B y b ψ)⟫_ℂ := by
          rw [ContinuousLinearMap.sum_apply, inner_sum, map_sum]
  have eA0 : RCLike.re ⟪ψ, A 0 0 ψ⟫_ℂ = q := by
    rw [hAexp, Fin.sum_univ_two, v00, v00, (row4_vals _ _ _ _).1, (row4_vals _ _ _ _).2.1]; ring
  have eA1 : RCLike.re ⟪ψ, A 1 0 ψ⟫_ℂ = q := by
    rw [hAexp, Fin.sum_univ_two, v10, v10, (row4_vals _ _ _ _).1, (row4_vals _ _ _ _).2.1]; ring
  have eB0 : RCLike.re ⟪ψ, B 0 1 ψ⟫_ℂ = q := by
    rw [hBexp, Fin.sum_univ_two, v00, v00, (row4_vals _ _ _ _).2.1, (row4_vals _ _ _ _).2.2.2]; ring
  have eB1 : RCLike.re ⟪ψ, B 1 1 ψ⟫_ℂ = q := by
    rw [hBexp, Fin.sum_univ_two, v01, v01, (row4_vals _ _ _ _).2.1, (row4_vals _ _ _ _).2.2.2]; ring
  -- norms
  have nA0 : ‖A 0 0 ψ‖ ^ 2 ≤ q := by
    rw [← eA0]; exact norm_sq_le_of_pos _ _ (hApos 0 0) (hApos 0 1) (by rw [add_comm]; exact hA2 0) ψ
  have nA1 : ‖A 1 0 ψ‖ ^ 2 ≤ q := by
    rw [← eA1]; exact norm_sq_le_of_pos _ _ (hApos 1 0) (hApos 1 1) (by rw [add_comm]; exact hA2 1) ψ
  have nB0 : ‖B 0 1 ψ‖ ^ 2 ≤ q := by
    rw [← eB0]; exact norm_sq_le_of_pos _ _ (hBpos 0 1) (hBpos 0 0) (hB2 0) ψ
  have nB1 : ‖B 1 1 ψ‖ ^ 2 ≤ q := by
    rw [← eB1]; exact norm_sq_le_of_pos _ _ (hBpos 1 1) (hBpos 1 0) (hB2 1) ψ
  -- cross terms between Alice and Bob vectors
  have cross : ∀ x y : Fin 3, RCLike.re ⟪A x 0 ψ, B y 1 ψ⟫_ℂ = Plam lam 0 1 x y := by
    intro x y
    rw [(hApos x 0).inner_left_eq_inner_right, ← hP]
  have c00 : RCLike.re ⟪A 0 0 ψ, B 0 1 ψ⟫_ℂ = 0 := by rw [cross, v00, (row4_vals _ _ _ _).2.1]
  have c01 : RCLike.re ⟪A 0 0 ψ, B 1 1 ψ⟫_ℂ = 0 := by rw [cross, v01, (row4_vals _ _ _ _).2.1]
  have c10 : RCLike.re ⟪A 1 0 ψ, B 0 1 ψ⟫_ℂ = 0 := by rw [cross, v10, (row4_vals _ _ _ _).2.1]
  have c11 : RCLike.re ⟪A 1 0 ψ, B 1 1 ψ⟫_ℂ = 0 := by rw [cross, v11, (row4_vals _ _ _ _).2.1]
  -- zero products
  have z1 : A 0 0 (B 2 0 ψ) = 0 := by
    apply prod_zero _ _ (hApos 0 0) (hBpos 2 0) (hcomm 0 0 2 0)
    rw [← hP, v02, (row4_vals _ _ _ _).1]
  have z2 : A 1 0 (B 2 1 ψ) = 0 := by
    apply prod_zero _ _ (hApos 1 0) (hBpos 2 1) (hcomm 1 0 2 1)
    rw [← hP, v12, (row4_vals _ _ _ _).2.1]
  have z3 : A 2 1 (B 0 1 ψ) = 0 := by
    apply prod_zero _ _ (hApos 2 1) (hBpos 0 1) (hcomm 2 1 0 1)
    rw [← hP, v20, (row4_vals _ _ _ _).2.2.2]
  have z4 : A 2 0 (B 1 1 ψ) = 0 := by
    apply prod_zero _ _ (hApos 2 0) (hBpos 1 1) (hcomm 2 0 1 1)
    rw [← hP, v21, (row4_vals _ _ _ _).2.1]
  have comm_apply : ∀ x a y b, B y b (A x a ψ) = A x a (B y b ψ) := by
    intro x a y b
    have := congrArg (fun F : H →L[ℂ] H => F ψ) (hcomm x a y b)
    simp only [ContinuousLinearMap.mul_apply] at this
    exact this.symm
  -- ⟨u0, u1⟩ = 0
  have cu : RCLike.re ⟪A 0 0 ψ, A 1 0 ψ⟫_ℂ = 0 := by
    have e : A 1 0 ψ = B 2 0 (A 1 0 ψ) + B 2 1 (A 1 0 ψ) := by
      rw [← ContinuousLinearMap.add_apply, hB2 2, ContinuousLinearMap.one_apply]
    rw [e, inner_add_right, ← (hBpos 2 0).inner_left_eq_inner_right, comm_apply, z1,
      comm_apply, z2, inner_zero_left, inner_zero_right, add_zero, map_zero]
  -- ⟨v0, v1⟩ = 0
  have cv : RCLike.re ⟪B 0 1 ψ, B 1 1 ψ⟫_ℂ = 0 := by
    have e : B 1 1 ψ = A 2 0 (B 1 1 ψ) + A 2 1 (B 1 1 ψ) := by
      rw [← ContinuousLinearMap.add_apply, hA2 2, ContinuousLinearMap.one_apply]
    rw [e, inner_add_right, z4, ← (hApos 2 1).inner_left_eq_inner_right, z3, inner_zero_left,
      inner_zero_right, add_zero, map_zero]
  -- the final estimate
  set u0 := A 0 0 ψ
  set u1 := A 1 0 ψ
  set w0 := B 0 1 ψ
  set w1 := B 1 1 ψ
  have hsym : ∀ x y : H, RCLike.re ⟪x, y⟫_ℂ = RCLike.re ⟪y, x⟫_ℂ := by
    intro x y
    rw [← inner_conj_symm, RCLike.conj_re]
  have hW : ‖u0 + u1 + w0 + w1‖ ^ 2 ≤ 4 * q := by
    rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]
    simp only [inner_add_left, map_add]
    rw [hsym u1 w1] at *
    have := c11; rw [hsym] at this
    nlinarith [c00, c01, c10, c11, cu, cv, hsym u1 w0, hsym u0 w1]
  have hψw : RCLike.re ⟪ψ, u0 + u1 + w0 + w1⟫_ℂ = 4 * q := by
    simp only [inner_add_right, map_add]
    rw [eA0, eA1, eB0, eB1]
    ring
  have hfin := norm_sub_sq (𝕜 := ℂ) ψ (u0 + u1 + w0 + w1)
  rw [hψw, hψ] at hfin
  have hnn := sq_nonneg ‖ψ - (u0 + u1 + w0 + w1)‖
  rw [hq] at hW hfin
  nlinarith

end QC2

end ZC

/-- **Proposition 3** (arXiv:2610.06604v1, p. 10). For every `0 < λ ≤ 1`, `P_λ ∉ Q_c(3,2)`.
Furthermore, for `0 ≤ λ ≤ 21 − 12√3` (58), `P_λ` satisfies the hypotheses of Theorem 2. -/
theorem solution :
    (∀ lam : ℝ, 0 < lam → lam ≤ 1 → Plam lam ∉ QuantumCommuting) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 21 - 12 * Real.sqrt 3 → ContractionCriterion (Plam lam)) :=
  ⟨fun lam h0 h1 => ZC.not_quantum lam h0 h1, fun lam h0 h1 => ZC.contraction_Plam lam h0 h1⟩
