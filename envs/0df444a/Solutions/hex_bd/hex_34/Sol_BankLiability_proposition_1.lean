-- Prove2me | solution 1 for BankLiability.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T11:17:25.709791+00:00
-- url     : https://prove2.me/submissions/0a012cfa-7f6c-49cb-9922-edc05e0d4401

import Mathlib
import Definitions.hex_d7.hex_20.Def_BankLiability_Params
import Definitions.hex_d4.hex_e9.Def_BankLiability_lam
import Definitions.hex_4f.hex_1d.Def_BankLiability_Model

open BankLiability

lemma bl_lam_pos (P : Params) : 0 < lam P := by
  have hs := P.sigma_pos
  have hr := P.r_pos
  unfold lam
  simp only
  have ha : 0 < P.sigma ^ 2 / 2 := by positivity
  apply div_pos _ (by positivity)
  set b := P.sigma ^ 2 / 2 - (P.r - P.delta)
  have h1 : b ^ 2 < b ^ 2 + 4 * (P.sigma ^ 2 / 2) * P.r := by nlinarith
  have h2 : |b| < Real.sqrt (b ^ 2 + 4 * (P.sigma ^ 2 / 2) * P.r) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  linarith [le_abs_self b]

lemma bl_part1 (P : Params) (V : ℝ) (hV : 0 < V) (D CB : ℝ) (hF : Feasible P V D CB)
    (hlt : defaultBoundary P V D CB < regBoundary P D) :
    ∃ CB' : ℝ, CB < CB' ∧ Feasible P V D CB' ∧
      debtValue P V D CB < debtValue P V D CB' ∧
      totalValue P V D CB < totalValue P V D CB' := by
  obtain ⟨hD0, hDV, hCB0, hVd⟩ := hF
  have hl := bl_lam_pos P
  have hr := P.r_pos
  have ht := P.tau_pos
  have ht1 := P.tau_lt_one
  have hb1 : 0 < 1 - P.beta := by linarith [P.alpha_lt_one, P.beta_lt_alpha]
  set k := (1 - P.tau) * (lam P / (1 + lam P)) / P.r with hk
  have hkpos : 0 < k := by
    have : 0 < 1 - P.tau := by linarith
    positivity
  have hVdCB : ∀ c, defaultBoundary P V D c =
      k * (premium P V D + depositCost P D) + k * c := by
    intro c; simp only [defaultBoundary, defaultBoundaryOf, hk]; ring
  set Vb := regBoundary P D with hVb
  have hVb0 : 0 ≤ Vb := div_nonneg hD0 hb1.le
  have hVbV : Vb < V := by
    rw [hVb, regBoundary, div_lt_iff₀ hb1]; linarith
  set ε := (Vb - defaultBoundary P V D CB) / k with hε
  have hεpos : 0 < ε := div_pos (by linarith) hkpos
  have hkε : k * ε = Vb - defaultBoundary P V D CB := by
    rw [hε]; field_simp
  have hVd' : defaultBoundary P V D (CB + ε) = Vb := by
    have h0 := hVdCB CB
    rw [hVdCB]; linarith [mul_add k CB ε]
  have hl0 : liqBoundary P V D CB = Vb := max_eq_left hlt.le
  have hl1 : liqBoundary P V D (CB + ε) = Vb := by
    rw [liqBoundary, hVd', ← hVb, max_self]
  have hp1 : statePriceAt P V Vb < 1 :=
    Real.rpow_lt_one (div_nonneg hVb0 hV.le) ((div_lt_one hV).mpr hVbV) hl
  have hq : 0 < (1 - statePriceAt P V Vb) / P.r := div_pos (by linarith) hr
  have hB : debtValue P V D (CB + ε) - debtValue P V D CB =
      ε * ((1 - statePriceAt P V Vb) / P.r) := by
    simp only [debtValue, hl0, hl1]; field_simp; ring
  have hE : equityValue P V D (CB + ε) - equityValue P V D CB =
      -(1 - P.tau) * ε * ((1 - statePriceAt P V Vb) / P.r) := by
    simp only [equityValue, equityGivenBoundary, hl0, hl1]; field_simp; ring
  refine ⟨CB + ε, by linarith, ⟨hD0, hDV, by linarith, by rw [hVd']; exact hVbV.le⟩, ?_, ?_⟩
  · nlinarith [mul_pos hεpos hq]
  · simp only [totalValue]
    nlinarith [mul_pos (mul_pos ht hεpos) hq]

theorem solution (P : Params) (V : ℝ) (hV : 0 < V) :
    (∀ D CB : ℝ, Feasible P V D CB → defaultBoundary P V D CB < regBoundary P D →
      ∃ CB' : ℝ, CB < CB' ∧ Feasible P V D CB' ∧
        debtValue P V D CB < debtValue P V D CB' ∧
        totalValue P V D CB < totalValue P V D CB') ∧
    (∀ D CB : ℝ, IsStrategic P V D CB → regBoundary P D ≤ defaultBoundary P V D CB) := by
  refine ⟨fun D CB hF hlt => bl_part1 P V hV D CB hF hlt, ?_⟩
  intro D CB ⟨hF, hmax⟩
  by_contra h
  obtain ⟨CB', -, hF', -, hT⟩ := bl_part1 P V hV D CB hF (lt_of_not_ge h)
  linarith [hmax D CB' hF']
