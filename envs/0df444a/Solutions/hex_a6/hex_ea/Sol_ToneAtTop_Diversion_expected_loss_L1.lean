-- Prove2me | solution 1 for ToneAtTop.Diversion.expected_loss_L1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:24.401291+00:00
-- url     : https://prove2.me/submissions/4ef1ca1f-df4f-491f-a825-ece0486d8eb8

import Mathlib
import Definitions.hex_1d.hex_60.Def_ToneAtTop_Diversion_Model

open ToneAtTop.Diversion
open MeasureTheory

theorem solution (P : Params) (hS : P.Standing) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1 - P.tau / P.xbar) :
    expectedLoss P c =
      (2 * P.lam * P.xbar + (1 - c) ^ 2 * P.xbar ^ 2 - P.p * P.tau ^ 2) /
        (2 * (1 - c) * P.xbar) := by
  classical
  rcases hS with ⟨hx, hlam, hp0, hp1, hbeta, hgamma, hgamma1, heta, htaux⟩
  have htau : 0 < P.tau := by
    exact div_pos (mul_pos (by linarith only [hbeta]) heta) hgamma
  let d := 1 - c
  have hdiv : P.tau / P.xbar < d := by dsimp [d]; linarith only [hc1]
  have hd : 0 < d := lt_trans (div_pos htau hx) hdiv
  have hdtx : P.tau < d * P.xbar := (div_lt_iff₀ hx).mp hdiv
  let t := P.tau / d
  have ht : 0 < t := div_pos htau hd
  have htx : t < P.xbar := by
    apply (div_lt_iff₀ hd).mpr
    simpa only [mul_comm] using hdtx
  have hdt : d * t = P.tau := by dsimp [t]; field_simp [hd.ne']
  have hgdt : (P.γ * d) * t = (1 - P.β) * P.ηH := by
    rw [mul_assoc, hdt]
    dsimp [Params.tau]
    field_simp [hgamma.ne']
  have hgd : 0 < P.γ * d := mul_pos hgamma hd
  have h_nc (x : ℝ) : Noncompliant P c x P.ηH ↔ t < x := by
    change P.ηH < P.β * P.ηH + (P.γ * d) * x ↔ t < x
    constructor
    · intro h
      by_contra hx'
      have hxle : x ≤ t := le_of_not_gt hx'
      have hmul := mul_le_mul_of_nonneg_left hxle hgd.le
      nlinarith only [h, hmul, hgdt]
    · intro h
      have hmul := mul_lt_mul_of_pos_left h hgd
      nlinarith only [hmul, hgdt]
  have h_low (x : ℝ) (hx0 : 0 ≤ x) : diverted P c x 0 = d * x := by
    by_cases hzero : x = 0
    · subst x
      simp [diverted, d, Noncompliant, utilCompliant, utilNoncompliant]
    · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hzero)
      have hnc : Noncompliant P c x 0 := by
        change 0 < P.β * 0 + (P.γ * d) * x
        simpa only [mul_zero, zero_add] using mul_pos hgd hxp
      change (if Noncompliant P c x 0 then d * x else 0) = d * x
      exact if_pos hnc
  let F : ℝ → ℝ := fun x =>
    (P.p * diverted P c x P.ηH + (1 - P.p) * diverted P c x 0) / P.xbar
  let k1 : ℝ := (1 - P.p) * d / P.xbar
  let k2 : ℝ := d / P.xbar
  have heq1 : Set.EqOn F (fun x => k1 * x) (Set.Ioc 0 t) := by
    intro x hxI
    have hnc : ¬ Noncompliant P c x P.ηH :=
      (h_nc x).not.mpr (not_lt.mpr hxI.2)
    have hhigh : diverted P c x P.ηH = 0 := by simp only [diverted, if_neg hnc]
    dsimp only [F]
    rw [hhigh, h_low x hxI.1.le]
    dsimp [k1]
    ring
  have heq2 : Set.EqOn F (fun x => k2 * x) (Set.Ioc t P.xbar) := by
    intro x hxI
    have hnc : Noncompliant P c x P.ηH := (h_nc x).mpr hxI.1
    have hhigh : diverted P c x P.ηH = d * x := by
      change (if Noncompliant P c x P.ηH then d * x else 0) = d * x
      exact if_pos hnc
    dsimp only [F]
    rw [hhigh, h_low x (le_of_lt (lt_trans ht hxI.1))]
    dsimp [k2]
    ring
  have hint1 : IntervalIntegrable (fun x => k1 * x) volume 0 t :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun x => k2 * x) volume t P.xbar :=
    (continuous_const.mul continuous_id).intervalIntegrable t P.xbar
  have hF1 : IntervalIntegrable F volume 0 t := by
    apply (intervalIntegrable_congr ?_).mpr hint1
    simpa only [Set.uIoc_of_le ht.le] using heq1
  have hF2 : IntervalIntegrable F volume t P.xbar := by
    apply (intervalIntegrable_congr ?_).mpr hint2
    simpa only [Set.uIoc_of_le htx.le] using heq2
  have hi1 : (∫ x in (0 : ℝ)..t, F x) = k1 * (t ^ 2 / 2) := by
    calc
      _ = ∫ x in (0 : ℝ)..t, k1 * x := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall fun x hxI =>
          heq1 (by simpa only [Set.uIoc_of_le ht.le] using hxI)
      _ = k1 * (t ^ 2 / 2) := by rw [intervalIntegral.integral_const_mul, integral_id]; simp
  have hi2 : (∫ x in t..P.xbar, F x) = k2 * ((P.xbar ^ 2 - t ^ 2) / 2) := by
    calc
      _ = ∫ x in t..P.xbar, k2 * x := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall fun x hxI =>
          heq2 (by simpa only [Set.uIoc_of_le htx.le] using hxI)
      _ = k2 * ((P.xbar ^ 2 - t ^ 2) / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_id]
  have hfull : (∫ x in (0 : ℝ)..P.xbar, F x) =
      k1 * (t ^ 2 / 2) + k2 * ((P.xbar ^ 2 - t ^ 2) / 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hF1 hF2, hi1, hi2]
  change (∫ x in (0 : ℝ)..P.xbar, F x) + P.lam / d = _
  rw [hfull]
  dsimp [k1, k2, t]
  change (1 - P.p) * d / P.xbar * ((P.tau / d) ^ 2 / 2) +
    d / P.xbar * ((P.xbar ^ 2 - (P.tau / d) ^ 2) / 2) + P.lam / d =
    (2 * P.lam * P.xbar + d ^ 2 * P.xbar ^ 2 - P.p * P.tau ^ 2) /
      (2 * d * P.xbar)
  field_simp [hd.ne', hx.ne'] <;> ring
