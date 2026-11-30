-- Prove2me | solution 1 for PriceMatchNeg.Symmetric.pm_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-10-20T11:44:56.173209+00:00
-- url     : https://prove2.me/submissions/8c1ff8df-aaaa-4e90-9aaf-2171cee05fb6

import Mathlib
import Definitions.hex_91.hex_68.Def_PriceMatchNeg_Symmetric_Model

namespace PriceMatchNeg.Symmetric

open Filter Topology





lemma nashProd_pos' {θ u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < nashProd θ u v := by
  unfold nashProd; positivity

lemma nashProd_zero_left' {θ v : ℝ} (hθ : 0 < θ) : nashProd θ 0 v = 0 := by
  unfold nashProd; rw [Real.zero_rpow hθ.ne']; simp

lemma nashProd_zero_right' {θ u : ℝ} (hθ : θ < 1) : nashProd θ u 0 = 0 := by
  unfold nashProd; rw [Real.zero_rpow (by linarith)]; simp

lemma log_nashProd' {θ u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log (nashProd θ u v) = θ * Real.log u + (1 - θ) * Real.log v := by
  unfold nashProd
  rw [Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.rpow_pos_of_pos hv _).ne',
    Real.log_rpow hu, Real.log_rpow hv]

lemma nashProd_le_of_log' {θ u v u0 v0 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu0 : 0 < u0)
    (hv0 : 0 < v0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 0 < u → 0 < v →
      θ * Real.log u + (1 - θ) * Real.log v ≤ θ * Real.log u0 + (1 - θ) * Real.log v0) :
    nashProd θ u v ≤ nashProd θ u0 v0 := by
  rcases hu.eq_or_lt with rfl | hu'
  · rw [nashProd_zero_left' hθ0]; exact (nashProd_pos' hu0 hv0).le
  rcases hv.eq_or_lt with rfl | hv'
  · rw [nashProd_zero_right' hθ1]; exact (nashProd_pos' hu0 hv0).le
  have := h hu' hv'
  rw [← log_nashProd' hu' hv', ← log_nashProd' hu0 hv0] at this
  exact (Real.log_le_log_iff (nashProd_pos' hu' hv') (nashProd_pos' hu0 hv0)).1 this

/-- Characterization of the generalized Nash bargaining solution when the buyer's payoff is a
positive multiple of the square of an affine decreasing function and the seller's gain is a concave
quadratic. -/
theorem nb_iff {θ cU y0 k g0 g1 c d : ℝ} {U V : ℝ → ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcU : 0 < cU) (hk : 0 < k) (hc : 0 < c) (hg0 : g0 ≤ 0) (hg1 : 0 ≤ g1)
    (hpk : g1 * k < 2 * c * y0)
    (hU : ∀ w, U w = cU * (y0 - k * w) ^ 2) (hV : ∀ w, V w - d = g0 + g1 * w - c * w ^ 2)
    (hex : ∃ w, 0 ≤ w ∧ 0 < y0 - k * w ∧ 0 < g0 + g1 * w - c * w ^ 2) (w : ℝ) :
    IsNashBargain θ U V d w ↔ 0 < w ∧ 0 < y0 - k * w ∧ 0 < g0 + g1 * w - c * w ^ 2 ∧
      (1 - θ) * (y0 - k * w) * (g1 - 2 * c * w) = 2 * θ * k * (g0 + g1 * w - c * w ^ 2) := by
  constructor
  · rintro ⟨⟨hw0, hUw, hVw⟩, hmax⟩
    obtain ⟨we, hwe0, hye, hGe⟩ := hex
    have hpe : 0 < nashProd θ (U we) (V we - d) :=
      nashProd_pos' (by rw [hU]; positivity) (by rw [hV]; exact hGe)
    have hmw := hmax we ⟨hwe0, by rw [hU]; positivity, by linarith [hV we]⟩
    have hGw : 0 < V w - d := by
      rcases (sub_nonneg.2 hVw).eq_or_lt with h | h
      · rw [← h, nashProd_zero_right' hθ1] at hmw; linarith
      · exact h
    have hUw' : 0 < U w := by
      rcases hUw.eq_or_lt with h | h
      · rw [← h, nashProd_zero_left' hθ0] at hmw; linarith
      · exact h
    have hy0 : y0 - k * w ≠ 0 := by intro h; rw [hU, h] at hUw'; simp at hUw'
    have hGw' := hGw
    rw [hV] at hGw'
    have hwpos : 0 < w := by
      rcases hw0.eq_or_lt with h | h
      · subst h; simp at hGw'; linarith
      · exact h
    have hy : 0 < y0 - k * w := by
      by_contra hneg
      have hlt : y0 - k * w < 0 := lt_of_le_of_ne (not_lt.1 hneg) hy0
      set w2 := (2 * y0 - k * w) / k with hw2
      have hkw2 : k * w2 = 2 * y0 - k * w := by rw [hw2]; field_simp
      have hy2 : y0 - k * w2 = -(y0 - k * w) := by linarith
      have hdiff : k ^ 2 * ((g0 + g1 * w2 - c * w2 ^ 2) - (g0 + g1 * w - c * w ^ 2)) =
          2 * (y0 - k * w) * (g1 * k - 2 * c * y0) := by
        have : k ^ 2 * ((g0 + g1 * w2 - c * w2 ^ 2) - (g0 + g1 * w - c * w ^ 2)) =
            (k * w2 - k * w) * (g1 * k - c * (k * w2 + k * w)) := by ring
        rw [this, hkw2]; ring
      have hpos : 0 < 2 * (y0 - k * w) * (g1 * k - 2 * c * y0) := by nlinarith
      have hG2 : (g0 + g1 * w - c * w ^ 2) < g0 + g1 * w2 - c * w2 ^ 2 := by
        rw [← hdiff] at hpos
        have := (mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < k ^ 2)).1 hpos
        linarith
      have hw2nn : 0 ≤ w2 := by
        by_contra h2
        push Not at h2
        nlinarith
      have hU2 : U w2 = U w := by rw [hU, hU, hy2]; ring
      have hm2 := hmax w2 ⟨hw2nn, by rw [hU]; positivity, by linarith [hV w2]⟩
      rw [hU2, hV, hV] at hm2
      have : nashProd θ (U w) (g0 + g1 * w - c * w ^ 2) <
          nashProd θ (U w) (g0 + g1 * w2 - c * w2 ^ 2) := by
        unfold nashProd
        apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hUw' _)
        exact Real.rpow_lt_rpow hGw'.le hG2 (by linarith)
      linarith
    refine ⟨hwpos, hy, hGw', ?_⟩
    -- first-order condition
    set f : ℝ → ℝ := fun z =>
      θ * Real.log (cU * (y0 - k * z) ^ 2) + (1 - θ) * Real.log (g0 + g1 * z - c * z ^ 2) with hf
    have hloc : IsLocalMax f w := by
      have e1 : ∀ᶠ z in 𝓝 w, 0 < z := lt_mem_nhds hwpos
      have e2 : ∀ᶠ z in 𝓝 w, 0 < y0 - k * z :=
        ContinuousAt.eventually_lt (f := fun _ => (0:ℝ)) (g := fun z => y0 - k * z)
          (by fun_prop) (by fun_prop) hy
      have e3 : ∀ᶠ z in 𝓝 w, 0 < g0 + g1 * z - c * z ^ 2 :=
        ContinuousAt.eventually_lt (f := fun _ => (0:ℝ)) (g := fun z => g0 + g1 * z - c * z ^ 2)
          (by fun_prop) (by fun_prop) hGw'
      filter_upwards [e1, e2, e3] with z hz1 hz2 hz3
      have hm := hmax z ⟨hz1.le, by rw [hU]; positivity, by linarith [hV z]⟩
      rw [hU, hU, hV, hV] at hm
      have hm' := Real.log_le_log (nashProd_pos' (by positivity) hz3) hm
      rw [log_nashProd' (by positivity) hz3, log_nashProd' (by positivity) hGw'] at hm'
      exact hm'
    have hd1 : HasDerivAt (fun z => cU * (y0 - k * z) ^ 2) (cU * (2 * (y0 - k * w) * (-k))) w := by
      have h0 : HasDerivAt (fun z => y0 - k * z) (-k) w := by
        simpa using ((hasDerivAt_id w).const_mul k).const_sub y0
      have := (h0.pow 2).const_mul cU
      exact this.congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun z => g0 + g1 * z - c * z ^ 2) (g1 - 2 * c * w) w := by
      have := ((hasDerivAt_const w g0).add ((hasDerivAt_id' w).const_mul g1)).sub
        ((hasDerivAt_pow 2 w).const_mul c)
      exact this.congr_deriv (by norm_num; ring)
    have hcy : cU * (y0 - k * w) ^ 2 ≠ 0 := by positivity
    have hdf : HasDerivAt f (θ * (cU * (2 * (y0 - k * w) * (-k)) / (cU * (y0 - k * w) ^ 2)) +
        (1 - θ) * ((g1 - 2 * c * w) / (g0 + g1 * w - c * w ^ 2))) w :=
      ((hd1.log hcy).const_mul θ).add ((hd2.log hGw'.ne').const_mul (1 - θ))
    have h0 := hloc.hasDerivAt_eq_zero hdf
    have hyne : y0 - k * w ≠ 0 := hy.ne'
    have hGne : g0 + g1 * w - c * w ^ 2 ≠ 0 := hGw'.ne'
    generalize hYY : y0 - k * w = Y at h0 hyne hy
    generalize hGG : g0 + g1 * w - c * w ^ 2 = GG at h0 hGne hGw'
    have hcU' : cU ≠ 0 := hcU.ne'
    field_simp at h0
    have hP : g1 - 2 * c * w = g1 - 2 * c * w := rfl
    linear_combination h0
  · rintro ⟨hw, hy, hG, hfoc⟩
    refine ⟨⟨hw.le, by rw [hU]; positivity, by linarith [hV w]⟩, ?_⟩
    rintro w' ⟨hw', hU', hV'⟩
    have hG' : 0 ≤ V w' - d := by linarith
    have hUw : 0 < U w := by rw [hU]; positivity
    have hGw : 0 < V w - d := by rw [hV]; exact hG
    apply nashProd_le_of_log' hθ0 hθ1 hUw hGw hU' hG'
    intro hu hv
    set y := y0 - k * w with hydef
    set G := g0 + g1 * w - c * w ^ 2 with hGdef
    set y' := y0 - k * w' with hy'def
    have hy'ne : y' ≠ 0 := by intro h0; rw [hU, ← hy'def, h0] at hu; simp at hu
    have hlogU : Real.log (U w') - Real.log (U w) ≤ 2 * (|y'| / y - 1) := by
      rw [← Real.log_div hu.ne' hUw.ne', hU, hU]
      have : cU * y' ^ 2 / (cU * y ^ 2) = (|y'| / y) ^ 2 := by
        rw [div_pow, sq_abs]; field_simp
      rw [this, Real.log_pow]
      have hpos : 0 < |y'| / y := div_pos (abs_pos.2 hy'ne) hy
      have := Real.log_le_sub_one_of_pos hpos
      push_cast; linarith
    have hlogG : Real.log (V w' - d) - Real.log (V w - d) ≤ (V w' - d) / G - 1 := by
      rw [← Real.log_div hv.ne' hGw.ne', hV w]
      exact Real.log_le_sub_one_of_pos (div_pos hv hG)
    have key : 2 * θ * (|y'| - y) * G + (1 - θ) * ((V w' - d) - G) * y ≤ 0 := by
      rw [hV w']
      have e : 2 * θ * (y' - y) * G + (1 - θ) * ((g0 + g1 * w' - c * w' ^ 2) - G) * y =
          -((1 - θ) * c * y * (w' - w) ^ 2) := by
        rw [hy'def, hydef, hGdef]; linear_combination (w' - w) * hfoc
      have hθ' : 0 ≤ 1 - θ := by linarith
      rcases le_or_gt 0 y' with hy'0 | hy'0
      · rw [abs_of_nonneg hy'0]
        rw [e]
        have : 0 ≤ (1 - θ) * c * y * (w' - w) ^ 2 := by positivity
        linarith
      · rw [abs_of_neg hy'0]
        -- k * expr = (1-θ) y (-c k u^2 - 2 y' P)
        set P := g1 - 2 * c * w with hP
        set u := w' - w with hu'
        have hfoc' : (1 - θ) * y * P = 2 * θ * k * G := hfoc
        have hexpr : k * (2 * θ * (-y' - y) * G + (1 - θ) * ((g0 + g1 * w' - c * w' ^ 2) - G) * y)
            = (1 - θ) * y * (-(c * k * u ^ 2) - 2 * y' * P) := by
          have : 2 * θ * (-y' - y) * G + (1 - θ) * ((g0 + g1 * w' - c * w' ^ 2) - G) * y
              = -((1 - θ) * c * y * (w' - w) ^ 2) - 4 * θ * y' * G := by linear_combination e
          rw [this]; linear_combination (2 * y') * hfoc'
        have hin : 0 ≤ c * k * u ^ 2 + 2 * y' * P := by
          rcases le_or_gt P 0 with hP0 | hP0
          · nlinarith [mul_nonneg (mul_nonneg hc.le hk.le) (sq_nonneg u),
              mul_nonneg (neg_nonneg.2 hy'0.le) (neg_nonneg.2 hP0)]
          · -- y' = y - k u, kP < 2 c y
            have hyu : y' = y - k * u := by rw [hy'def, hydef, hu']; ring
            have hkP : k * P < 2 * c * y := by
              have e1 : k * P = g1 * k - 2 * c * k * w := by rw [hP]; ring
              have e2 : 2 * c * y = 2 * c * y0 - 2 * c * k * w := by rw [hydef]; ring
              linarith
            have h2 : 0 ≤ c * k * (c * k * u ^ 2 + 2 * y' * P) := by
              have : c * k * (c * k * u ^ 2 + 2 * y' * P) =
                  (c * k * u - k * P) ^ 2 + k * P * (2 * c * y - k * P) := by
                rw [hyu]; ring
              rw [this]
              have : 0 ≤ k * P * (2 * c * y - k * P) := by
                apply mul_nonneg (by positivity); linarith
              positivity
            exact (mul_nonneg_iff_of_pos_left (by positivity : (0:ℝ) < c * k)).1 h2
        have : k * (2 * θ * (-y' - y) * G + (1 - θ) * ((g0 + g1 * w' - c * w' ^ 2) - G) * y) ≤ 0 := by
          rw [hexpr]
          have h1y : 0 ≤ (1 - θ) * y := by positivity
          have := mul_nonneg h1y hin
          have e3 : (1 - θ) * y * (-(c * k * u ^ 2) - 2 * y' * P) =
              -((1 - θ) * y * (c * k * u ^ 2 + 2 * y' * P)) := by ring
          linarith
        by_contra hX
        push Not at hX
        have := mul_pos hk hX
        linarith
    have hcomb : θ * (2 * (|y'| / y - 1)) + (1 - θ) * ((V w' - d) / G - 1) ≤ 0 := by
      have : θ * (2 * (|y'| / y - 1)) + (1 - θ) * ((V w' - d) / G - 1) =
          (2 * θ * (|y'| - y) * G + (1 - θ) * ((V w' - d) - G) * y) / (y * G) := by
        field_simp
      rw [this]; exact div_nonpos_of_nonpos_of_nonneg key (by positivity)
    have hθ' : 0 ≤ 1 - θ := by linarith
    have i1 := mul_le_mul_of_nonneg_left hlogU hθ0.le
    have i2 := mul_le_mul_of_nonneg_left hlogG hθ'
    linarith






section Base
variable (P : Params)

lemma xHat_eq (wi wj : ℝ) : xHat P wi wj =
    ((2 - P.γ - P.γ ^ 2) * P.a - (2 - P.γ ^ 2) * wi + P.γ * wj) / ((1 - P.γ ^ 2) * (4 - P.γ ^ 2)) :=
  rfl

lemma std_facts (hS : P.Standing) :
    0 < 1 - P.γ ^ 2 ∧ 0 < 4 - P.γ ^ 2 ∧ 0 < 2 - P.γ ^ 2 ∧ 0 < 2 - P.γ - P.γ ^ 2 ∧
      0 < (1 + P.γ) * (2 - P.γ) := by
  obtain ⟨ha, hg0, hg1⟩ := hS
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma demand_pHat (hS : P.Standing) (wi wj : ℝ) :
    demand P (pHat P wi wj) (pHat P wj wi) = xHat P wi wj := by
  obtain ⟨h1, h2, -, -, -⟩ := std_facts P hS
  unfold demand pHat xHat
  field_simp
  ring

lemma piB_eq (hS : P.Standing) (wi wj : ℝ) :
    piB P wi wj = (1 - P.γ ^ 2) * xHat P wi wj ^ 2 := by
  obtain ⟨h1, h2, -, -, -⟩ := std_facts P hS
  unfold piB retailProfit
  rw [demand_pHat P hS]
  unfold pHat xHat
  field_simp
  ring

lemma piS_eq (hS : P.Standing) (wi wj : ℝ) :
    piS P wi wj = wi * xHat P wi wj + wj * xHat P wj wi := by
  unfold piS
  rw [demand_pHat P hS, demand_pHat P hS]

lemma piMs_eq (w : ℝ) : piMs P w = w * (P.a - w) / 2 := by
  unfold piMs pMono; ring

lemma piMb_eq (w : ℝ) : piMb P w = (P.a - w) ^ 2 / 4 := by
  unfold piMb monoProfit pMono; ring

lemma piS_diag (hS : P.Standing) (w : ℝ) :
    piS P w w = 2 * w * (P.a - w) / ((1 + P.γ) * (2 - P.γ)) := by
  obtain ⟨h1, h2, -, -, h5⟩ := std_facts P hS
  have h1' : (1 - P.γ) ≠ 0 := by have := hS.2.2; intro h; linarith
  have h2' : (2 + P.γ) ≠ 0 := by have := hS.2.1; intro h; linarith
  have h3' : (1 + P.γ) ≠ 0 := by have := hS.2.1; intro h; linarith
  have h4' : (2 - P.γ) ≠ 0 := by have := hS.2.2; intro h; linarith
  rw [piS_eq P hS, xHat_eq]
  have e1 : (1 - P.γ ^ 2) * (4 - P.γ ^ 2) = (1 - P.γ) * (1 + P.γ) * (2 - P.γ) * (2 + P.γ) := by ring
  rw [e1]
  field_simp
  ring

lemma piB_diag (hS : P.Standing) (w : ℝ) :
    piB P w w = (1 - P.γ) * (P.a - w) ^ 2 / ((1 + P.γ) * (2 - P.γ) ^ 2) := by
  have h1' : (1 - P.γ) ≠ 0 := by have := hS.2.2; intro h; linarith
  have h2' : (2 + P.γ) ≠ 0 := by have := hS.2.1; intro h; linarith
  have h3' : (1 + P.γ) ≠ 0 := by have := hS.2.1; intro h; linarith
  have h4' : (2 - P.γ) ≠ 0 := by have := hS.2.2; intro h; linarith
  rw [piB_eq P hS, xHat_eq]
  have e1 : (1 - P.γ ^ 2) * (4 - P.γ ^ 2) = (1 - P.γ) * (1 + P.γ) * (2 - P.γ) * (2 + P.γ) := by ring
  rw [e1]
  field_simp
  ring

end Base






theorem monopoly_bargain' (P : Params) (hS : P.Standing) (θj : ℝ) (hθ : ValidPower θj) :
    (∀ w, IsMonoBargain P θj w ↔ w = (1 - θj) * P.a / 2) ∧
    piMs P ((1 - θj) * P.a / 2) = (1 - θj ^ 2) * P.a ^ 2 / 8 := by
  obtain ⟨ha, -, -⟩ := hS
  obtain ⟨hθ0, hθ1⟩ := hθ
  refine ⟨fun w => ?_, by rw [piMs_eq]; ring⟩
  unfold IsMonoBargain
  rw [nb_iff (cU := 1 / 4) (y0 := P.a) (k := 1) (g0 := 0) (g1 := P.a / 2) (c := 1 / 2) hθ0 hθ1
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by positivity) (by linarith)
    (fun w => by rw [piMb_eq]; ring) (fun w => by rw [piMs_eq]; ring)
    ⟨P.a / 2, by positivity, by linarith, by nlinarith⟩ w]
  constructor
  · rintro ⟨hw, hy, hG, hfoc⟩
    have : (P.a - 1 * w) * ((1 - θj) * P.a / 2 - w) = 0 := by linear_combination hfoc
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · rintro rfl
    have h1 : 0 < 1 - θj := by linarith
    have h2 : 0 < (1 - θj) * P.a * ((1 + θj) * P.a) := by positivity
    refine ⟨by positivity, by nlinarith, by nlinarith, by ring⟩

theorem diagonal_profits' (P : Params) (hS : P.Standing) :
    (∀ w, piS P w w = 2 * w * (P.a - w) / ((1 + P.γ) * (2 - P.γ))) ∧
    StrictMonoOn (fun w => piS P w w) (Set.Icc 0 (P.a / 2)) ∧
    (∀ w, piB P w w = (1 - P.γ) * (P.a - w) ^ 2 / ((1 + P.γ) * (2 - P.γ) ^ 2)) ∧
    StrictAntiOn (fun w => piB P w w) (Set.Icc 0 P.a) := by
  obtain ⟨-, -, -, -, hs⟩ := std_facts P hS
  have hγ1 : 0 < 1 - P.γ := by linarith [hS.2.2]
  have hγ2 : 0 < 2 - P.γ := by linarith [hS.2.2]
  have hγ3 : 0 < 1 + P.γ := by linarith [hS.2.1]
  refine ⟨piS_diag P hS, ?_, piB_diag P hS, ?_⟩
  · intro x hx y hy hxy
    simp only [piS_diag P hS]
    apply div_lt_div_of_pos_right _ hs
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  · intro x hx y hy hxy
    simp only [piB_diag P hS]
    apply div_lt_div_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_left _ hγ1
    nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem monopoly' (P : Params) (hS : P.Standing) (w : ℝ) :
    (∀ p, (∀ q, monoProfit P w q ≤ monoProfit P w p) ↔ p = pMono P w) ∧
    piMb P w = (P.a - w) ^ 2 / 4 ∧
    piMs P w = w * (P.a - w) / 2 := by
  refine ⟨fun p => ⟨fun h => ?_, fun h q => ?_⟩, piMb_eq P w, piMs_eq P w⟩
  · have := h (pMono P w)
    unfold monoProfit pMono at *
    nlinarith [sq_nonneg (p - (P.a + w) / 2)]
  · subst h
    unfold monoProfit pMono
    nlinarith [sq_nonneg (q - (P.a + w) / 2)]






theorem pm_equilibrium' (P : Params) (hS : P.Standing) (θi θj : ℝ)
    (hθi : ValidPower θi) (hθj : ValidPower θj) :
    ∀ w, IsPMPrice P θi θj w ↔ w = wPM P θi θj := by
  intro w
  obtain ⟨ha, hγ0, hγ1⟩ := hS
  obtain ⟨hi0, hi1⟩ := hθi
  obtain ⟨hj0, hj1⟩ := hθj
  have hS : P.Standing := ⟨ha, hγ0, hγ1⟩
  have hmb := monopoly_bargain' P hS θj ⟨hj0, hj1⟩
  set s := (1 + P.γ) * (2 - P.γ) with hs
  have hs0 : 0 < s := by rw [hs]; nlinarith
  have hs4 : s < 4 := by rw [hs]; nlinarith
  have hs2 : 2 ≤ s := by rw [hs]; nlinarith
  set d := (1 - θj ^ 2) * P.a ^ 2 / 8 with hd
  -- reduce to a single Nash bargain
  have hred : IsPMPrice P θi θj w ↔ w ∈ Set.Icc 0 P.a ∧
      IsNashBargain θi (fun v => piB P v v) (fun v => piS P v v) d w := by
    constructor
    · rintro ⟨hw, wh, hwh, hnb⟩
      have : wh = (1 - θj) * P.a / 2 := (hmb.1 wh).1 hwh
      rw [this, hmb.2] at hnb
      exact ⟨hw, hnb⟩
    · rintro ⟨hw, hnb⟩
      refine ⟨hw, (1 - θj) * P.a / 2, (hmb.1 _).2 rfl, ?_⟩
      rw [hmb.2]; exact hnb
  have hγa : 0 < 1 - P.γ := by linarith
  set σ := 1 / s with hσ
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hsσ : s * σ = 1 := by rw [hσ]; field_simp
  have hd0 : 0 < d := by
    have : 0 < 1 - θj ^ 2 := by nlinarith
    rw [hd]; positivity
  have hex : ∃ v, 0 ≤ v ∧ 0 < P.a - 1 * v ∧ 0 < -d + 2 * P.a * σ * v - 2 * σ * v ^ 2 := by
    refine ⟨P.a / 2, by positivity, by linarith, ?_⟩
    have e : -d + 2 * P.a * σ * (P.a / 2) - 2 * σ * (P.a / 2) ^ 2 =
        P.a ^ 2 * (4 - s * (1 - θj ^ 2)) / (8 * s) := by
      rw [hd, hσ]; field_simp; ring
    rw [e]
    have : 0 < 4 - s * (1 - θj ^ 2) := by nlinarith
    positivity
  have hnb := fun v => nb_iff (θ := θi) (cU := (1 - P.γ) / ((1 + P.γ) * (2 - P.γ) ^ 2)) (y0 := P.a)
    (k := 1) (g0 := -d) (g1 := 2 * P.a * σ) (c := 2 * σ) (U := fun v => piB P v v)
    (V := fun v => piS P v v) (d := d) hi0 hi1 (div_pos hγa (mul_pos (by linarith) (pow_pos (by linarith) 2))) one_pos (by linarith)
    (by linarith) (by positivity)
    (by nlinarith [mul_pos hσ0 ha])
    (fun v => by rw [piB_diag P hS]; ring)
    (fun v => by rw [piS_diag P hS, ← hs, hσ]; ring) hex v
  rw [hred, hnb w]
  -- the square root
  set Δ := 1 - P.γ * θi + P.γ ^ 2 * θi + θi ^ 2 + (1 + P.γ) * (2 - P.γ) * θi * θj ^ 2 with hΔ
  have hΔs : Δ = 1 - P.γ * θi + P.γ ^ 2 * θi + θi ^ 2 + s * θi * θj ^ 2 := by rw [hΔ, hs]
  have hsj : 0 < s * θj ^ 2 := by positivity
  have hΔlo : (1 - θi) ^ 2 < Δ := by
    rw [hΔs]; nlinarith [mul_pos hi0 hsj, mul_nonneg hγ0 hγa.le]
  have hΔhi : Δ < (3 - θi) ^ 2 := by
    rw [hΔs]
    have h1 : s * θj ^ 2 < 2 + (P.γ - P.γ ^ 2) * θj ^ 2 := by
      rw [hs]; nlinarith [mul_pos hj0 hj0]
    have h2 : (P.γ - P.γ ^ 2) * θj ^ 2 ≤ P.γ - P.γ ^ 2 := by
      have : 0 ≤ P.γ - P.γ ^ 2 := by nlinarith
      have : θj ^ 2 ≤ 1 := by nlinarith
      nlinarith
    nlinarith [mul_lt_mul_of_pos_left h1 hi0, mul_le_mul_of_nonneg_left h2 hi0.le]
  have hΔ0 : 0 ≤ Δ := le_trans (sq_nonneg _) hΔlo.le
  set r := Real.sqrt Δ with hr
  have hr2 : r ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hr2' : r ^ 2 = 1 - P.γ * θi + P.γ ^ 2 * θi + θi ^ 2 + s * θi * θj ^ 2 := hr2.trans hΔs
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrlo : 1 - θi < r := (Real.lt_sqrt (by linarith)).2 hΔlo
  have hrhi : r < 3 - θi := (Real.sqrt_lt' (by linarith)).2 hΔhi
  have hwPM : wPM P θi θj = (3 - θi - r) * P.a / 4 := by rw [wPM, hr, hΔ]
  rw [hwPM]
  -- the FOC is the quadratic equation
  have hquad : ∀ v, s * ((1 - θi) * (P.a - 1 * v) * (2 * P.a * σ - 2 * (2 * σ) * v) -
      2 * θi * 1 * (-d + 2 * P.a * σ * v - 2 * σ * v ^ 2)) =
      4 * ((v - (3 - θi - r) * P.a / 4) * (v - (3 - θi + r) * P.a / 4)) := by
    intro v
    rw [hd]
    linear_combination ((1 - θi) * (P.a - v) * (2 * P.a - 4 * v) - 2 * θi * (2 * P.a * v - 2 * v ^ 2))
      * hsσ + (P.a ^ 2 / 4) * hr2'
  constructor
  · rintro ⟨-, hw, hy, hG, hfoc⟩
    have h0 := hquad w
    rw [hfoc, sub_self, mul_zero] at h0
    have hlt : 0 < (1 - θi) * (P.a - 1 * w) * (2 * P.a * σ - 2 * (2 * σ) * w) := by
      rw [hfoc]; positivity
    have h3 : 0 < 2 * P.a * σ - 2 * (2 * σ) * w :=
      pos_of_mul_pos_right hlt (by have : 0 < 1 - θi := by linarith
                                   positivity)
    have h4 : w < P.a / 2 := by
      have h3' : 0 < 2 * σ * (P.a - 2 * w) := by linarith
      have := (mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < 2 * σ)).1 h3'
      linarith
    have h5 : (w - (3 - θi - r) * P.a / 4) * (w - (3 - θi + r) * P.a / 4) = 0 :=
      (mul_eq_zero.1 h0.symm).resolve_left (by norm_num)
    rcases mul_eq_zero.1 h5 with h | h
    · linarith only [h]
    · linarith only [h, h4, mul_pos (by linarith only [hrlo, hi1] : 0 < 1 - θi + r) ha]
  · intro hw
    have h30 : 0 < 3 - θi - r := by linarith only [hrhi]
    have hw0 : 0 < (3 - θi - r) * P.a / 4 := div_pos (mul_pos h30 ha) (by norm_num)
    have hwa : (3 - θi - r) * P.a / 4 < P.a / 2 := by
      linarith only [mul_pos (by linarith only [hrlo] : 0 < r - 1 + θi) ha]
    have hfoc : (1 - θi) * (P.a - 1 * w) * (2 * P.a * σ - 2 * (2 * σ) * w) =
        2 * θi * 1 * (-d + 2 * P.a * σ * w - 2 * σ * w ^ 2) := by
      have h0 := hquad w
      have hz : w - (3 - θi - r) * P.a / 4 = 0 := by rw [hw]; ring
      rw [hz, zero_mul, mul_zero] at h0
      exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hs0.ne')
    have hp1 : 0 < 1 - θi := by linarith only [hi1]
    have hp2 : 0 < P.a - 1 * w := by rw [hw]; linarith only [hwa, ha]
    have hp3 : 0 < 2 * P.a * σ - 2 * (2 * σ) * w := by
      have : 0 < 2 * σ * (P.a - 2 * w) := mul_pos (by linarith only [hσ0])
        (by rw [hw]; linarith only [hwa])
      linarith only [this]
    have hpos := mul_pos (mul_pos hp1 hp2) hp3
    refine ⟨⟨by rw [hw]; exact hw0.le, by rw [hw]; linarith only [hwa, ha]⟩, by rw [hw]; exact hw0,
      hp2, ?_, hfoc⟩
    rw [hfoc] at hpos
    exact (mul_pos_iff_of_pos_left (by linarith only [hi0] : (0:ℝ) < 2 * θi * 1)).1 hpos



end PriceMatchNeg.Symmetric

open PriceMatchNeg.Symmetric

theorem solution (P : Params) (hS : P.Standing) (θi θj : ℝ)
    (hθi : ValidPower θi) (hθj : ValidPower θj) :
    ∀ w, IsPMPrice P θi θj w ↔ w = wPM P θi θj := pm_equilibrium' P hS θi θj hθi hθj
