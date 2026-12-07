-- Prove2me | solution 1 for DRBaseline.savings_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:29:16.678706+00:00
-- url     : https://prove2.me/submissions/026f024d-954d-4e12-b866-7f26537e6544

import Mathlib
import Definitions.hex_0a.hex_56.Def_DRBaseline_IsBestResponse
import Definitions.hex_57.hex_a9.Def_DRBaseline_demandReduction
import Definitions.hex_de.hex_65.Def_DRBaseline_overestimation
import Definitions.hex_02.hex_55.Def_DRBaseline_underestimation
import Definitions.hex_3b.hex_bc.Def_DRBaseline_netSavings
import Definitions.hex_10.hex_12.Def_DRBaseline_noProgramCost
import Definitions.hex_4a.hex_45.Def_DRBaseline_totalCost

open MeasureTheory Set
open scoped Interval

namespace DRBaselineSD

open DRBaseline

lemma uniq {cs b r ω x y : ℝ} (hx : IsCustomerOptimal cs b r ω x) (hy : y ≤ ω)
    (h : ∀ s', s' ≤ ω → s' ≠ y → customerObj cs b r ω s' < customerObj cs b r ω y) :
    x = y := by
  by_contra hne
  have h1 := h x hx.1 hne
  have h2 := hx.2 y hy
  linarith

/-- Above `ω_B` the customer shifts nothing. -/
lemma opt_zero_B {cs b r ω x a : ℝ} (hcs : 0 < cs) (ha : r = cs * a) (hr : 0 < r)
    (hω : 0 ≤ ω) (hx : IsCustomerOptimal cs b r ω x) (h : 2 * b + a < 2 * ω) : x = 0 := by
  have ha0 : 0 < a := by
    by_contra h; have h := not_lt.1 h; nlinarith
  apply uniq hx hω
  intro s' hs' hne
  unfold customerObj estReduction
  have h0 : 0 ≤ r * max (b - (ω - 0)) 0 - cs / 2 * 0 ^ 2 := by
    have := le_max_right (b - (ω - 0)) 0; nlinarith
  rcases le_total (b - (ω - s')) 0 with hh | hh
  · rw [max_eq_right hh]
    have : 0 < s' ^ 2 := by positivity
    nlinarith
  · rw [max_eq_left hh]
    have : 0 < cs * a * (2 * ω - 2 * b - a) := mul_pos (mul_pos hcs ha0) (by linarith)
    subst ha; nlinarith [mul_nonneg hcs.le (sq_nonneg (a - s'))]

/-- Above `ω_A`, while `ω ≤ r/c_s`, the customer shifts nothing. -/
lemma opt_zero_A {cs b r ω x a : ℝ} (hcs : 0 < cs) (ha : r = cs * a)
    (hω : 0 ≤ ω) (hωa : ω ≤ a) (hx : IsCustomerOptimal cs b r ω x)
    (h : 2 * b * r < cs * ω ^ 2) : x = 0 := by
  apply uniq hx hω
  intro s' hs' hne
  unfold customerObj estReduction
  have h0 : 0 ≤ r * max (b - (ω - 0)) 0 - cs / 2 * 0 ^ 2 := by
    have := le_max_right (b - (ω - 0)) 0
    have : 0 ≤ r := by rw [ha]; nlinarith
    nlinarith
  rcases le_total (b - (ω - s')) 0 with hh | hh
  · rw [max_eq_right hh]
    have : 0 < s' ^ 2 := by positivity
    nlinarith
  · rw [max_eq_left hh]
    have : 0 ≤ (ω - s') * (cs * (2 * a - ω - s')) :=
      mul_nonneg (by linarith) (mul_nonneg hcs.le (by linarith))
    subst ha; nlinarith

/-- With no rebate the customer shifts nothing. -/
lemma opt_zero_r {cs b ω x : ℝ} (hcs : 0 < cs) (hω : 0 ≤ ω)
    (hx : IsCustomerOptimal cs b 0 ω x) : x = 0 := by
  apply uniq hx hω
  intro s' _ hne
  unfold customerObj estReduction
  have : 0 < s' ^ 2 := by positivity
  nlinarith

lemma piece {f g : ℝ → ℝ} (hg : Continuous g) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ x ∈ Ioo u v, f x = g x) :
    IntervalIntegrable f volume u v ∧ ∫ x in u..v, f x = ∫ x in u..v, g x := by
  have e : EqOn f g (Ioo u v) := h
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le huv).1
      (hg.intervalIntegrable u v)).congr_fun e.symm measurableSet_Ioo
  · rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo e

lemma omega1_le (Ω cs b r : ℝ) : omega1 Ω cs b r ≤ 2 * Ω := by
  unfold omega1; split_ifs <;> exact min_le_right _ _

/-- An optimal shift is nonnegative. -/
lemma opt_nonneg {cs b r ω x : ℝ} (hcs : 0 < cs) (hr : 0 ≤ r) (hω : 0 ≤ ω)
    (hx : IsCustomerOptimal cs b r ω x) : 0 ≤ x := by
  by_contra hneg
  push Not at hneg
  have h := hx.2 0 hω
  unfold customerObj estReduction at h
  have hm : max (b - (ω - x)) 0 ≤ max (b - (ω - 0)) 0 := max_le_max (by linarith) le_rfl
  have := mul_le_mul_of_nonneg_left hm hr
  have : 0 < x ^ 2 := by nlinarith
  nlinarith

/-- Above `ω₁` the customer shifts nothing. -/
lemma opt_above {Ω cs b r ω x : ℝ} (hcs : 0 < cs) (hr : 0 ≤ r) (hω0 : 0 ≤ ω)
    (hω2 : ω ≤ 2 * Ω) (hx : IsCustomerOptimal cs b r ω x) (h : omega1 Ω cs b r < ω) :
    x = 0 := by
  rcases hr.eq_or_lt with h0 | hr0
  · subst h0; exact opt_zero_r hcs hω0 hx
  set a := r / cs with ha_def
  have ha : r = cs * a := by rw [ha_def]; field_simp
  have ha0 : 0 < a := div_pos hr0 hcs
  have hhalf : r / (2 * cs) = a / 2 := by rw [ha_def]; field_simp
  unfold omega1 at h
  split_ifs at h with hbr
  · have hB : omegaB cs b r < ω := by
      rcases min_lt_iff.1 h with h | h
      · exact h
      · linarith
    rw [omegaB, div_lt_iff₀ (by positivity), ha] at hB
    exact opt_zero_B hcs ha hr0 hω0 hx (by nlinarith)
  · have hA : omegaA cs b r < ω := by
      rcases min_lt_iff.1 h with h | h
      · exact h
      · linarith
    have hωpos : 0 < ω := lt_of_le_of_lt (Real.sqrt_nonneg _) hA
    rw [omegaA, Real.sqrt_lt' hωpos, div_lt_iff₀ hcs] at hA
    rcases le_or_gt ω a with hωa | hωa
    · exact opt_zero_A hcs ha hω0 hωa hx (by linarith)
    · rw [hhalf] at hbr
      have h2 : a / 2 > b := by
        by_contra hh
        exact hbr ⟨not_lt.1 hh, by linarith⟩
      exact opt_zero_B hcs ha hr0 hω0 hx (by linarith)

/-- Between `b` and `ω₁` the customer shifts at least `ω − b`. -/
lemma opt_ge {Ω cs b r ω x : ℝ} (hcs : 0 < cs) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hx : IsCustomerOptimal cs b r ω x) (hbω : b < ω) (h1 : ω < omega1 Ω cs b r) :
    ω - b ≤ x := by
  by_contra hlt
  push Not at hlt
  have hS : estReduction b ω x = 0 := max_eq_right (by linarith)
  have hobj : customerObj cs b r ω x ≤ 0 := by
    unfold customerObj; rw [hS]; nlinarith [sq_nonneg x]
  have hω0 : 0 < ω := by linarith
  have hEω : estReduction b ω ω = b := by
    unfold estReduction; rw [show b - (ω - ω) = b by ring, max_eq_left hb]
  suffices ∃ y, y ≤ ω ∧ 0 < customerObj cs b r ω y by
    obtain ⟨y, hy, hpos⟩ := this
    have := hx.2 y hy
    linarith
  unfold omega1 at h1
  split_ifs at h1 with hbr
  · have hB : ω < omegaB cs b r := lt_of_lt_of_le h1 (min_le_left _ _)
    rw [omegaB, lt_div_iff₀ (by positivity)] at hB
    rcases hr.eq_or_lt with h0 | hr0
    · subst h0; nlinarith
    set a := r / cs with ha_def
    have ha : r = cs * a := by rw [ha_def]; field_simp
    have ha0 : 0 < a := div_pos hr0 hcs
    rcases le_or_gt a ω with haω | haω
    · refine ⟨a, haω, ?_⟩
      unfold customerObj estReduction
      rw [max_eq_left (by rw [ha] at hB; nlinarith)]
      rw [ha] at hB ⊢
      nlinarith [mul_pos hcs ha0]
    · refine ⟨ω, le_rfl, ?_⟩
      unfold customerObj; rw [hEω]
      have hab : a ≤ 2 * b := by
        have := hbr.1
        rw [div_le_iff₀ (by positivity), ha] at this; nlinarith
      rw [ha]
      have : ω ^ 2 < a ^ 2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left this hcs]
  · have hA : ω < omegaA cs b r := lt_of_lt_of_le h1 (min_le_left _ _)
    rw [omegaA, Real.lt_sqrt hω0.le, lt_div_iff₀ hcs] at hA
    refine ⟨ω, le_rfl, ?_⟩
    unfold customerObj; rw [hEω]; nlinarith

/-- On the region where the estimate is linear in the shift, the optimal shift is the clamp
of `r/c_s` to `[lo, ω]`. -/
lemma opt_clamp {cs b r ω x a lo : ℝ} (hcs : 0 < cs) (ha : r = cs * a)
    (hx : IsCustomerOptimal cs b r ω x) (hlo : lo ≤ x) (hlo0 : 0 ≤ b - ω + lo)
    (hloω : lo ≤ ω) : x = max lo (min a ω) := by
  set c := max lo (min a ω) with hc
  have hcω : c ≤ ω := max_le hloω (min_le_right _ _)
  have hloc : lo ≤ c := le_max_left _ _
  have h := hx.2 c hcω
  unfold customerObj estReduction at h
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h
  have hxω := hx.1
  have hprod : 0 ≤ (c - x) * (a - c) := by
    by_cases hm : lo ≤ min a ω
    · rw [hc, max_eq_right hm]
      rcases le_total a ω with h' | h'
      · rw [min_eq_left h']; simp
      · rw [min_eq_right h']; exact mul_nonneg (by linarith) (by linarith)
    · push Not at hm
      rw [hc, max_eq_left hm.le]
      have hma : min a ω = a := by
        rcases le_total a ω with h' | h'
        · exact min_eq_left h'
        · rw [min_eq_right h'] at hm; linarith
      rw [hma] at hm
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  subst ha
  have : cs * (c - x) ^ 2 ≤ 0 := by nlinarith
  have : (c - x) ^ 2 = 0 := le_antisymm (by
    by_contra hh; push Not at hh; nlinarith [mul_pos hcs hh]) (sq_nonneg _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

lemma inner_phi (Φ K k : ℝ) (hΦ : 0 < Φ) :
    ∫ φ in (0 : ℝ)..2 * Φ, (K + k * φ) / (2 * Φ) = K + k * Φ := by
  have : (fun φ : ℝ => (K + k * φ) / (2 * Φ)) =
      fun φ => K / (2 * Φ) + (k / (2 * Φ)) * φ := by
    funext φ; ring
  rw [this, intervalIntegral.integral_add intervalIntegrable_const
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

end DRBaselineSD

open DRBaseline DRBaselineSD in
theorem solution (ρ Ω Λ Φ cs chp clp : ℝ) (hΩ : 0 < Ω) (hΛ : 0 < Λ)
    (hΛΩ : Λ < Ω) (hΦ : 0 < Φ) (hcs : 0 < cs) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : clp < chp)
    (s : ℝ → ℝ → ℝ → ℝ) (hs : IsBestResponse Ω cs s) (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    totalCost ρ Ω Λ Φ chp clp s b r =
        noProgramCost ρ Ω Λ Φ chp clp - netSavings Ω ρ (chp - clp) s b r ∧
    netSavings Ω ρ (chp - clp) s b r =
        (chp - clp - r) * demandReduction Ω ρ s b r - r * overestimation Ω ρ b +
          r * underestimation Ω cs ρ b r := by
  set w1 := omega1 Ω cs b r with hw1
  have hw12 : w1 ≤ 2 * Ω := omega1_le Ω cs b r
  set M := min (max b w1) (2 * Ω) with hM
  have hM0 : 0 ≤ M := le_min (le_trans hb (le_max_left _ _)) (by linarith)
  have hM2 : M ≤ 2 * Ω := min_le_right _ _
  set F : ℝ → ℝ := fun ω => s b r ω with hF
  set E : ℝ → ℝ := fun ω => estReduction b ω (s b r ω) with hE
  set Gs : ℝ → ℝ := fun ω =>
    if ω < M then max (max (ω - b) 0) (min (r / cs) ω) else 0 with hGs
  set Gg : ℝ → ℝ := fun ω => if ω < M then b - ω else 0 with hGg
  -- pointwise description off the finite set `{b, ω₁, 2Ω}`
  have hpt : ∀ ω, 0 < ω → ω < 2 * Ω → ω ≠ b → ω ≠ w1 →
      F ω = Gs ω ∧ E ω = Gs ω + Gg ω := by
    intro ω h0 h2 hnb hnw
    have hx := hs b r ω hb hr h0.le h2.le
    have hx0 := opt_nonneg hcs hr h0.le hx
    simp only [hF, hE, hGs, hGg]
    by_cases hωM : ω < M
    · rw [if_pos hωM, if_pos hωM]
      have hωmax : ω < max b w1 := lt_of_lt_of_le hωM (min_le_left _ _)
      have hlo : max (ω - b) 0 ≤ s b r ω := by
        rcases lt_or_gt_of_ne hnb with hωb | hωb
        · exact max_le (by linarith) hx0
        · have hωw : ω < w1 := by
            rcases lt_max_iff.1 hωmax with h | h
            · linarith
            · exact h
          exact max_le (opt_ge hcs hb hr hx hωb hωw) hx0
      have hlo0 : 0 ≤ b - ω + max (ω - b) 0 := by
        rcases le_total (ω - b) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have hloω : max (ω - b) 0 ≤ ω := max_le (by linarith) h0.le
      have hcl := opt_clamp (a := r / cs) hcs (by field_simp) hx hlo hlo0 hloω
      refine ⟨hcl, ?_⟩
      unfold estReduction
      rw [max_eq_left (by linarith), ← hcl]
      ring
    · rw [if_neg hωM, if_neg hωM]
      have hne : ω ≠ max b w1 := by
        rcases le_total b w1 with h | h
        · rw [max_eq_right h]; exact hnw
        · rw [max_eq_left h]; exact hnb
      have hgt : max b w1 < ω := by
        push Not at hωM
        rcases min_le_iff.1 hωM with h | h
        · exact lt_of_le_of_ne h (Ne.symm hne)
        · linarith
      have hz := opt_above hcs hr h0.le h2.le hx (lt_of_le_of_lt (le_max_right _ _) hgt)
      refine ⟨hz, ?_⟩
      rw [hz]
      unfold estReduction
      rw [max_eq_right (by linarith [le_max_left b w1])]
      ring
  have hae : ∀ᵐ ω ∂volume, ω ∈ Ι (0 : ℝ) (2 * Ω) →
      F ω = Gs ω ∧ E ω = Gs ω + Gg ω := by
    have hfin : ({b, w1, 2 * Ω} : Set ℝ).Finite := by simp
    have h0 := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)
    filter_upwards [h0] with ω hω hmem
    rw [uIoc_of_le (by linarith)] at hmem
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hω
    exact hpt ω hmem.1 (lt_of_le_of_ne hmem.2 hω.2.2) hω.1 hω.2.1
  -- integrability and integrals of the piecewise functions
  obtain ⟨iGs1, -⟩ := piece (f := Gs)
    (g := fun ω => max (max (ω - b) 0) (min (r / cs) ω)) (by fun_prop) hM0
    (fun ω hω => by simp only [hGs, if_pos hω.2])
  obtain ⟨iGs2, -⟩ := piece (f := Gs) (g := fun _ => 0) continuous_const hM2
    (fun ω hω => by simp only [hGs, if_neg (not_lt.2 hω.1.le)])
  have iGs := iGs1.trans iGs2
  obtain ⟨iGg1, eGg1⟩ := piece (f := Gg) (g := fun ω => b - ω) (by fun_prop) hM0
    (fun ω hω => by simp only [hGg, if_pos hω.2])
  obtain ⟨iGg2, eGg2⟩ := piece (f := Gg) (g := fun _ => 0) continuous_const hM2
    (fun ω hω => by simp only [hGg, if_neg (not_lt.2 hω.1.le)])
  have iGg := iGg1.trans iGg2
  have hIGg : ∫ ω in (0 : ℝ)..2 * Ω, Gg ω = b * M - M ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals iGg1 iGg2, eGg1, eGg2,
      intervalIntegral.integral_sub (f := fun _ => b) (g := fun x => x) intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul,
      intervalIntegral.integral_zero]
    ring
  have iF : IntervalIntegrable F volume 0 (2 * Ω) :=
    iGs.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (hae.mono fun ω h hm => (h hm).1.symm))
  have iE : IntervalIntegrable E volume 0 (2 * Ω) :=
    (iGs.add iGg).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (hae.mono fun ω h hm => (h hm).2.symm))
  have hIF : ∫ ω in (0 : ℝ)..2 * Ω, F ω = ∫ ω in (0 : ℝ)..2 * Ω, Gs ω :=
    intervalIntegral.integral_congr_ae (hae.mono fun ω h hm => (h hm).1)
  have hIE : ∫ ω in (0 : ℝ)..2 * Ω, E ω =
      (∫ ω in (0 : ℝ)..2 * Ω, F ω) + (b * M - M ^ 2 / 2) := by
    rw [hIF, ← hIGg, ← intervalIntegral.integral_add iGs iGg]
    exact intervalIntegral.integral_congr_ae (hae.mono fun ω h hm => (h hm).2)
  set IF := ∫ ω in (0 : ℝ)..2 * Ω, F ω with hIFdef
  set IE := ∫ ω in (0 : ℝ)..2 * Ω, E ω with hIEdef
  -- the firm's net savings
  have hNS : netSavings Ω ρ (chp - clp) s b r =
      ρ * ((chp - clp) * IF - r * IE) / (2 * Ω) := by
    unfold netSavings
    have : (fun ω => ((chp - clp) * s b r ω - r * estReduction b ω (s b r ω)) / (2 * Ω)) =
        fun ω => ((chp - clp) / (2 * Ω)) * F ω - (r / (2 * Ω)) * E ω := by
      funext ω; simp only [hF, hE]; ring
    rw [this, intervalIntegral.integral_sub (iF.const_mul _) (iE.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hX : demandReduction Ω ρ s b r = ρ * IF / (2 * Ω) := by
    unfold demandReduction
    rw [intervalIntegral.integral_div]; ring
  set m0 := min b (2 * Ω) with hm0
  have hm00 : 0 ≤ m0 := le_min hb (by linarith)
  have hXo : overestimation Ω ρ b = ρ * (b * m0 - m0 ^ 2 / 2) / (2 * Ω) := by
    unfold overestimation
    rw [← intervalIntegral.integral_of_le hm00, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun _ => b) (g := fun x => x) intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have hXu : underestimation Ω cs ρ b r =
      ρ * (if b ≤ w1 then (w1 - b) ^ 2 / 2 else 0) / (2 * Ω) := by
    unfold underestimation
    split_ifs with hbw
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbw,
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub (f := fun x => x) (g := fun _ => b)
        (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
      ring
    · rw [Icc_eq_empty hbw]; simp
  -- the identity `∫ (S − s) = ∫_0^M (b − ω)` matches `X_o − X_u`
  have hkey : b * M - M ^ 2 / 2 =
      (b * m0 - m0 ^ 2 / 2) - (if b ≤ w1 then (w1 - b) ^ 2 / 2 else 0) := by
    split_ifs with hbw
    · have h1 : M = w1 := by rw [hM, max_eq_right hbw, min_eq_left hw12]
      have h2 : m0 = b := by rw [hm0, min_eq_left (by linarith)]
      rw [h1, h2]; ring
    · have h1 : M = m0 := by rw [hM, max_eq_left (by linarith)]
      rw [h1]; ring
  refine ⟨?_, ?_⟩
  · unfold totalCost noProgramCost
    have hinner : ∀ ω : ℝ, (∫ φ in (0 : ℝ)..2 * Φ,
        (chp * (ω - s b r ω) + r * estReduction b ω (s b r ω) + clp * (φ + s b r ω)) /
          (2 * Φ)) =
        (chp * (ω - s b r ω) + r * estReduction b ω (s b r ω) + clp * s b r ω) + clp * Φ := by
      intro ω
      rw [← inner_phi Φ _ clp hΦ]
      congr 1; funext φ; ring
    have hinner2 : ∀ l : ℝ, (∫ φ in (0 : ℝ)..2 * Φ, (clp * l + clp * φ) / (2 * Φ)) =
        clp * l + clp * Φ := fun l => inner_phi Φ _ clp hΦ
    simp_rw [hinner, hinner2]
    have hout : (fun ω => ((chp * (ω - s b r ω) + r * estReduction b ω (s b r ω) +
        clp * s b r ω) + clp * Φ) / (2 * Ω)) =
        fun ω => ((chp / (2 * Ω)) * ω + clp * Φ / (2 * Ω)) +
          ((r / (2 * Ω)) * E ω - ((chp - clp) / (2 * Ω)) * F ω) := by
      funext ω; simp only [hF, hE]; ring
    have hout2 : (fun l => (clp * l + clp * Φ) / (2 * Λ)) =
        fun l => (clp / (2 * Λ)) * l + clp * Φ / (2 * Λ) := by
      funext l; ring
    rw [hout, hout2,
      intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop)
        ((iE.const_mul _).sub (iF.const_mul _)),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (iE.const_mul _) (iF.const_mul _),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    rw [hNS]
    field_simp
    ring
  · rw [hNS, hX, hXo, hXu, hIE, hkey]
    ring
