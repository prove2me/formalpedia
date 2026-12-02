-- Prove2me | solution 1 for ToneAtTop.Diversion.lemma_1_increasing
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:15.956155+00:00
-- url     : https://prove2.me/submissions/8fabba67-4dec-4f62-825e-708e222feede

import Mathlib
import Definitions.hex_1d.hex_60.Def_ToneAtTop_Diversion_Model

open ToneAtTop.Diversion

theorem solution (P : ToneAtTop.Diversion.Params) (hS : P.Standing)
    (hL1b : 1 - 2 * P.lam * P.xbar / P.tau ^ 2 < P.p) :
    StrictMonoOn (expectedLoss P) (Set.Ico (1 - P.tau / P.xbar) 1) := by
  rcases hS with ⟨hxbar_pos, hlam_pos, hp_pos, hp_lt_one, hbeta_lt_one,
    hgamma_pos, hgamma_lt_one, heta_pos, htau_lt_xbar⟩

  have htau_pos : 0 < P.tau := by
    rw [Params.tau]
    exact div_pos (mul_pos (by linarith [hbeta_lt_one]) heta_pos) hgamma_pos

  -- On the interval under consideration, the high type never diverts,
  -- while the low type always diverts for x > 0.
  have h_expected : ∀ c ∈ Set.Ico (1 - P.tau / P.xbar) 1,
      expectedLoss P c =
        (1 - P.p) * (1 - c) * P.xbar / 2 + P.lam / (1 - c) := by
    intro c hc
    have hc_lt_one : c < 1 := hc.2
    have hc_lower : 1 - P.tau / P.xbar ≤ c := hc.1
    have h1mc_pos : 0 < 1 - c := by linarith
    have h1mc_nonneg : 0 ≤ 1 - c := h1mc_pos.le
    have h1mc_le_tau_div : 1 - c ≤ P.tau / P.xbar := by linarith

    -- The high type's diversion indicator is always false on `Icc 0 xbar`.
    have h_high_not :
        ∀ x ∈ Set.Icc (0 : ℝ) P.xbar, ¬ Noncompliant P c x P.ηH := by
      intro x hxIcc hnc
      rw [Noncompliant, utilCompliant, utilNoncompliant] at hnc
      have hbase : (1 - P.β) * P.ηH < P.γ * (1 - c) * x := by
        nlinarith [hnc]
      have hcx_le_tau : (1 - c) * x ≤ P.tau := by
        calc
          (1 - c) * x ≤ (1 - c) * P.xbar :=
            mul_le_mul_of_nonneg_left hxIcc.2 h1mc_nonneg
          _ ≤ (P.tau / P.xbar) * P.xbar :=
            mul_le_mul_of_nonneg_right h1mc_le_tau_div hxbar_pos.le
          _ = P.tau := by field_simp [hxbar_pos.ne']
      have hgamma_tau : P.γ * P.tau = (1 - P.β) * P.ηH := by
        rw [Params.tau]
        field_simp [hgamma_pos.ne']
      have hle : P.γ * (1 - c) * x ≤ (1 - P.β) * P.ηH := by
        calc
          P.γ * (1 - c) * x = P.γ * ((1 - c) * x) := by ring
          _ ≤ P.γ * P.tau := mul_le_mul_of_nonneg_left hcx_le_tau hgamma_pos.le
          _ = (1 - P.β) * P.ηH := hgamma_tau
      linarith

    -- The low type's diversion indicator is true for all x > 0.
    have h_low_noncomp : ∀ x : ℝ, 0 < x → Noncompliant P c x 0 := by
      intro x hxpos
      rw [Noncompliant, utilCompliant, utilNoncompliant]
      simp
      exact mul_pos (mul_pos hgamma_pos h1mc_pos) hxpos

    have hdiv_high :
        ∀ x ∈ Set.Icc (0 : ℝ) P.xbar, diverted P c x P.ηH = 0 := by
      intro x hxIcc
      rw [diverted]
      simp [h_high_not x hxIcc]

    have hdiv_low :
        ∀ x ∈ Set.Icc (0 : ℝ) P.xbar, diverted P c x 0 = (1 - c) * x := by
      intro x hxIcc
      by_cases hx0 : x = 0
      · subst x
        simp [diverted, Noncompliant, utilCompliant, utilNoncompliant]
      · have hxpos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hx0)
        rw [diverted]
        simp [h_low_noncomp x hxpos]

    have h_integral_eq :
        (∫ x in (0 : ℝ)..P.xbar,
            (P.p * diverted P c x P.ηH + (1 - P.p) * diverted P c x 0) /
              P.xbar) =
          ∫ x in (0 : ℝ)..P.xbar,
            ((1 - P.p) * (1 - c) * x / P.xbar) := by
      apply intervalIntegral.integral_congr
      intro x hxI
      have hxIcc : x ∈ Set.Icc (0 : ℝ) P.xbar := by
        simpa [Set.uIcc_of_le hxbar_pos.le] using hxI
      dsimp only
      rw [hdiv_high x hxIcc, hdiv_low x hxIcc]
      ring

    have h_integral_eval :
        (∫ x in (0 : ℝ)..P.xbar, ((1 - P.p) * (1 - c) * x / P.xbar)) =
          (1 - P.p) * (1 - c) * P.xbar / 2 := by
      calc
        (∫ x in (0 : ℝ)..P.xbar, ((1 - P.p) * (1 - c) * x / P.xbar))
            = ∫ x in (0 : ℝ)..P.xbar,
                (((1 - P.p) * (1 - c) / P.xbar) * x) := by
              apply intervalIntegral.integral_congr
              intro x hxI
              ring
        _ = (((1 - P.p) * (1 - c) / P.xbar) *
              ∫ x in (0 : ℝ)..P.xbar, x) := by
              rw [intervalIntegral.integral_const_mul]
        _ = (1 - P.p) * (1 - c) * P.xbar / 2 := by
              rw [integral_id]
              field_simp [hxbar_pos.ne'] <;> ring

    unfold expectedLoss costK
    rw [h_integral_eq, h_integral_eval]

  intro a ha b hb hab
  rw [h_expected a ha, h_expected b hb]

  let A : ℝ := (1 - P.p) * P.xbar / 2
  let da : ℝ := 1 - a
  let db : ℝ := 1 - b

  suffices hmain : A * da + P.lam / da < A * db + P.lam / db by
    dsimp [A, da, db] at hmain
    nlinarith

  have hda_pos : 0 < da := by dsimp [da]; linarith only [ha.2]
  have hdb_pos : 0 < db := by dsimp [db]; linarith only [hb.2]
  have hda_db_pos : 0 < da - db := by dsimp [da, db]; linarith
  have hda_le : da ≤ P.tau / P.xbar := by dsimp [da]; linarith only [ha.1]
  have hdb_le : db ≤ P.tau / P.xbar := by dsimp [db]; linarith only [hb.1]

  -- Multiplicative estimate at the left endpoint.
  have hL1b' : 1 - P.p < 2 * P.lam * P.xbar / P.tau ^ 2 := by
    linarith [hL1b]
  have htau2_pos : 0 < P.tau ^ 2 := pow_pos htau_pos 2
  have hkey_mul : (1 - P.p) * P.tau ^ 2 < 2 * P.lam * P.xbar := by
    calc
      (1 - P.p) * P.tau ^ 2 <
          (2 * P.lam * P.xbar / P.tau ^ 2) * P.tau ^ 2 :=
        mul_lt_mul_of_pos_right hL1b' htau2_pos
      _ = 2 * P.lam * P.xbar := by field_simp [htau2_pos.ne']
  have hkey_mul_x :
      (1 - P.p) * P.tau ^ 2 * P.xbar < 2 * P.lam * P.xbar ^ 2 := by
    calc
      (1 - P.p) * P.tau ^ 2 * P.xbar =
          ((1 - P.p) * P.tau ^ 2) * P.xbar := by ring
      _ < (2 * P.lam * P.xbar) * P.xbar :=
        mul_lt_mul_of_pos_right hkey_mul hxbar_pos
      _ = 2 * P.lam * P.xbar ^ 2 := by ring
  have hkey : (1 - P.p) * P.xbar / 2 <
      P.lam * P.xbar ^ 2 / P.tau ^ 2 := by
    rw [lt_div_iff₀ htau2_pos]
    nlinarith [hkey_mul_x]

  -- Since da, db ≤ tau / xbar, their product is at most tau^2 / xbar^2.
  have htau_div_nonneg : 0 ≤ P.tau / P.xbar :=
    div_nonneg htau_pos.le hxbar_pos.le
  have hprod_le : da * db ≤ (P.tau / P.xbar) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hda_le hdb_le hdb_pos.le htau_div_nonneg
  have hprod_pos : 0 < da * db := mul_pos hda_pos hdb_pos
  have h_inv_le : P.xbar ^ 2 / P.tau ^ 2 ≤ 1 / (da * db) := by
    calc
      P.xbar ^ 2 / P.tau ^ 2 = 1 / ((P.tau / P.xbar) ^ 2) := by
        field_simp [htau_pos.ne', hxbar_pos.ne'] <;> ring
      _ ≤ 1 / (da * db) := one_div_le_one_div_of_le hprod_pos hprod_le

  have hlam_ge :
      P.lam * P.xbar ^ 2 / P.tau ^ 2 ≤ P.lam / (da * db) := by
    calc
      P.lam * P.xbar ^ 2 / P.tau ^ 2 =
          P.lam * (P.xbar ^ 2 / P.tau ^ 2) := by ring
      _ ≤ P.lam * (1 / (da * db)) :=
        mul_le_mul_of_nonneg_left h_inv_le hlam_pos.le
      _ = P.lam / (da * db) := by ring

  have hlam_gt : A < P.lam / (da * db) := by
    dsimp [A]
    exact lt_of_lt_of_le hkey hlam_ge

  -- Strict monotonicity of d ↦ A d + lam / d on the relevant range.
  have hfactor_neg : A - P.lam / (da * db) < 0 := sub_neg.mpr hlam_gt
  have hsub_eq : A * da + P.lam / da - (A * db + P.lam / db) =
      (da - db) * (A - P.lam / (da * db)) := by
    field_simp [hda_pos.ne', hdb_pos.ne'] <;> ring
  have hdiff_neg : A * da + P.lam / da - (A * db + P.lam / db) < 0 := by
    rw [hsub_eq]
    exact mul_neg_of_pos_of_neg hda_db_pos hfactor_neg
  linarith
