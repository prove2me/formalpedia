-- Prove2me | solution 1 for BOLDSelect.Balance.gamma_closed_form_balance_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:13:34.924202+00:00
-- url     : https://prove2.me/submissions/8f103562-dad2-4753-9f7d-760d7a5b6a94

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma
import Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- `F(v) - F(v₀) = (A+B) φ(v/v₀)` for the weighted-harmonic-mean minimiser. -/
lemma g7_min (A B p q v : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) :
    A * (((A + B) / (A / p + B / q)) / p - 1 - Real.log (((A + B) / (A / p + B / q)) / p)) +
      B * (((A + B) / (A / p + B / q)) / q - 1 - Real.log (((A + B) / (A / p + B / q)) / q)) ≤
    A * (v / p - 1 - Real.log (v / p)) + B * (v / q - 1 - Real.log (v / q)) := by
  set L := A / p + B / q with hL
  have hL0 : 0 < L := by positivity
  set v0 := (A + B) / L with hv0
  have hv00 : 0 < v0 := by positivity
  have hvL : v0 * L = A + B := by rw [hv0]; field_simp
  have h1 : Real.log (v0 / p) = Real.log v0 - Real.log p := Real.log_div hv00.ne' hp.ne'
  have h2 : Real.log (v0 / q) = Real.log v0 - Real.log q := Real.log_div hv00.ne' hq.ne'
  have h3 : Real.log (v / p) = Real.log v - Real.log p := Real.log_div hv.ne' hp.ne'
  have h4 : Real.log (v / q) = Real.log v - Real.log q := Real.log_div hv.ne' hq.ne'
  have h5 : Real.log (v / v0) = Real.log v - Real.log v0 := Real.log_div hv.ne' hv00.ne'
  have h6 := Real.log_le_sub_one_of_pos (div_pos hv hv00)
  rw [h1, h2, h3, h4]
  have e : A * (v / p) + B * (v / q) - (A * (v0 / p) + B * (v0 / q)) = (A + B) * (v / v0 - 1) := by
    have : A * (v / p) + B * (v / q) = v * L := by rw [hL]; ring
    have h' : A * (v0 / p) + B * (v0 / q) = v0 * L := by rw [hL]; ring
    rw [this, h', ← hvL]; field_simp
  rw [h5] at h6
  have hAB : 0 < A + B := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h6 hAB.le]

lemma g7_between (A B p q : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) :
    q < (A + B) / (A / p + B / q) ∧ (A + B) / (A / p + B / q) < p := by
  have hL0 : 0 < A / p + B / q := by positivity
  constructor
  · rw [lt_div_iff₀ hL0]
    have : q * (A / p) < A := by
      rw [mul_div_assoc', div_lt_iff₀ hp]; nlinarith
    have h2 : q * (B / q) = B := by field_simp
    nlinarith
  · rw [div_lt_iff₀ hL0, mul_add]
    have h1 : p * (A / p) = A := by field_simp
    have h2 : B < p * (B / q) := by rw [mul_div_assoc', lt_div_iff₀ hq]; nlinarith
    linarith

lemma g7_phi_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ s - 1 - Real.log s := by
  have := Real.log_le_sub_one_of_pos hs; linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (U : Fin M → ℝ) (hU : ∀ x, U x = (q xstar * k xstar + q x * k x) /
      (q xstar * k xstar / μ xstar + q x * k x / μ x))
    (h5 : ∑ x ∈ univ.erase xstar, k xstar * (U x / μ xstar - 1 - Real.log (U x / μ xstar)) /
      (k x * (U x / μ x - 1 - Real.log (U x / μ x))) = 1)
    (h6 : ∀ y z, y ≠ xstar → z ≠ xstar →
      q xstar * k xstar * Real.log (μ xstar / U y) + q y * k y * Real.log (μ y / U y) =
      q xstar * k xstar * Real.log (μ xstar / U z) + q z * k z * Real.log (μ z / U z))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 ≤ β x) (hβ1 : ∑ x, β x = 1) (x : Fin M) (hx : x ≠ xstar) :
    ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (q x) * rateE Fam x v (μ x)) := by
  have hrate : ∀ x v θ, 0 < θ → 0 < v →
      rateE Fam x v θ = ENNReal.ofReal (k x * (v / θ - 1 - Real.log (v / θ))) := by
    intro x v θ hθ hv
    unfold rateE
    rw [rateI_gamma Fam k hk hFam x v θ hθ, if_pos hv]
    exact EReal.real_coe_toENNReal _
  set F : Fin M → ℝ → ℝ := fun w v =>
    (q xstar * k xstar) * (v / μ xstar - 1 - Real.log (v / μ xstar)) +
      (q w * k w) * (v / μ w - 1 - Real.log (v / μ w)) with hF
  have hbt : ∀ w, w ≠ xstar → μ w < U w ∧ U w < μ xstar := fun w hw => by
    rw [hU w]
    exact g7_between (q xstar * k xstar) (q w * k w) (μ xstar) (μ w) (mul_pos (hq _) (hk _))
      (mul_pos (hq _) (hk _)) (hμpos _) (hμpos _) (hxstar w hw)
  have hval : ∀ w, w ≠ xstar → ∀ v ∈ Icc (μ w) (μ xstar),
      ENNReal.ofReal (q xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (q w) * rateE Fam w v (μ w) = ENNReal.ofReal (F w v) := by
    intro w hw v hv
    have hv0 : 0 < v := lt_of_lt_of_le (hμpos w) hv.1
    have h1 := g7_phi_nonneg _ (div_pos hv0 (hμpos xstar))
    have h2 := g7_phi_nonneg _ (div_pos hv0 (hμpos w))
    have := hk xstar; have := hk w; have := hq xstar; have := hq w
    rw [hrate xstar v _ (hμpos _) hv0, hrate w v _ (hμpos _) hv0,
      ← ENNReal.ofReal_mul (hq _).le, ← ENNReal.ofReal_mul (hq _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp only [hF]; ring
  have hFmin : ∀ w, w ≠ xstar → ∀ v, 0 < v → F w (U w) ≤ F w v := by
    intro w hw v hv
    have := g7_min (q xstar * k xstar) (q w * k w) (μ xstar) (μ w) v (mul_pos (hq _) (hk _))
      (mul_pos (hq _) (hk _)) (hμpos _) (hμpos _) hv
    rw [← hU w] at this
    simpa only [hF] using this
  have hinf : ∀ w, w ≠ xstar →
      (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (q w) * rateE Fam w v (μ w)) = ENNReal.ofReal (F w (U w)) := by
    intro w hw
    obtain ⟨b1, b2⟩ := hbt w hw
    apply le_antisymm
    · refine le_trans (iInf₂_le (U w) ⟨b1.le, b2.le⟩) ?_
      rw [hval w hw _ ⟨b1.le, b2.le⟩]
    · refine le_iInf₂ fun v hv => ?_
      rw [hval w hw v hv]
      exact ENNReal.ofReal_le_ofReal (hFmin w hw v (lt_of_lt_of_le (hμpos w) hv.1))
  -- the value at the minimiser in logarithmic form
  have hFlog : ∀ w, w ≠ xstar → F w (U w) =
      q xstar * k xstar * Real.log (μ xstar / U w) + q w * k w * Real.log (μ w / U w) := by
    intro w hw
    obtain ⟨b1, _⟩ := hbt w hw
    have hU0 : 0 < U w := (hμpos w).trans b1
    have hD : 0 < q xstar * k xstar / μ xstar + q w * k w / μ w := by
      have := hq xstar; have := hq w; have := hk xstar; have := hk w
      have := hμpos xstar; have := hμpos w; positivity
    have hUD : U w * (q xstar * k xstar / μ xstar + q w * k w / μ w) = q xstar * k xstar + q w * k w := by
      rw [hU w, div_mul_cancel₀ _ hD.ne']
    have l1 : Real.log (μ xstar / U w) = - Real.log (U w / μ xstar) := by
      rw [← Real.log_inv, inv_div]
    have l2 : Real.log (μ w / U w) = - Real.log (U w / μ w) := by
      rw [← Real.log_inv, inv_div]
    simp only [hF]
    rw [l1, l2]
    have e1 : q xstar * k xstar * (U w / μ xstar) + q w * k w * (U w / μ w) =
        q xstar * k xstar + q w * k w := by
      rw [← hUD]; ring
    linear_combination e1
  apply balance_conditions_optimal Fam μ xstar q (fun x => (hq x).le) hq1 U
    (fun w hw => ⟨(hbt w hw).1.le, (hbt w hw).2.le⟩) ?_ ?_ ?_ ?_ ?_ β hβ hβ1 x hx
  · intro w hw v hv
    obtain ⟨b1, b2⟩ := hbt w hw
    rw [hval w hw _ ⟨b1.le, b2.le⟩, hval w hw v hv]
    exact ENNReal.ofReal_le_ofReal (hFmin w hw v (lt_of_lt_of_le (hμpos w) hv.1))
  · intro w hw
    obtain ⟨b1, _⟩ := hbt w hw
    have hU0 : 0 < U w := (hμpos w).trans b1
    rw [hrate w _ _ (hμpos _) hU0, ENNReal.ofReal_pos]
    have hne1 : U w / μ w ≠ 1 := by rw [Ne, div_eq_one_iff_eq (hμpos w).ne']; exact b1.ne'
    have := Real.log_lt_sub_one_of_pos (div_pos hU0 (hμpos w)) hne1
    have := hk w; nlinarith
  · intro w hw
    obtain ⟨b1, _⟩ := hbt w hw
    have hU0 : 0 < U w := (hμpos w).trans b1
    rw [hrate w _ _ (hμpos _) hU0, hrate xstar _ _ (hμpos _) hU0]
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  · have hterm : ∀ w ∈ univ.erase xstar,
        rateE Fam xstar (U w) (μ xstar) / rateE Fam w (U w) (μ w) =
        ENNReal.ofReal (k xstar * (U w / μ xstar - 1 - Real.log (U w / μ xstar)) /
          (k w * (U w / μ w - 1 - Real.log (U w / μ w)))) := by
      intro w hw
      have hw' := ne_of_mem_erase hw
      obtain ⟨b1, _⟩ := hbt w hw'
      have hU0 : 0 < U w := (hμpos w).trans b1
      have hne1 : U w / μ w ≠ 1 := by rw [Ne, div_eq_one_iff_eq (hμpos w).ne']; exact b1.ne'
      have hQ : 0 < k w * (U w / μ w - 1 - Real.log (U w / μ w)) := by
        have := Real.log_lt_sub_one_of_pos (div_pos hU0 (hμpos w)) hne1
        have := hk w; nlinarith
      rw [hrate xstar _ _ (hμpos _) hU0, hrate w _ _ (hμpos _) hU0, ENNReal.ofReal_div_of_pos hQ]
    rw [sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg, h5, ENNReal.ofReal_one]
    intro w hw
    have hw' := ne_of_mem_erase hw
    obtain ⟨b1, _⟩ := hbt w hw'
    have hU0 : 0 < U w := (hμpos w).trans b1
    have h1 := g7_phi_nonneg _ (div_pos hU0 (hμpos xstar))
    have h2 := g7_phi_nonneg _ (div_pos hU0 (hμpos w))
    have := hk xstar; have := hk w
    positivity
  · intro y z hy hz
    rw [hinf y hy, hinf z hz, hFlog y hy, hFlog z hz, h6 y z hy hz]


