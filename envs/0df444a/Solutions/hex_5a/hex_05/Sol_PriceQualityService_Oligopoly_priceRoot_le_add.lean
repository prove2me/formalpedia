-- Prove2me | solution 1 for PriceQualityService.Oligopoly.priceRoot_le_add
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T11:08:58.493317+00:00
-- url     : https://prove2.me/submissions/ed3fb014-1851-4dfd-ab06-21afc2d0027f

import Mathlib
import Definitions.hex_b8.hex_b7.Def_PriceQualityService_Oligopoly_PriceRoot

open PriceQualityService.Oligopoly in
theorem solution (k w A : ℝ) (h : 1 ≤ A - Real.exp (w - priceRoot k w A)) :
    priceRoot k w A ≤ A + k := by
  have hA : 0 < A := by
    have := Real.exp_pos (w - priceRoot k w A); linarith
  have hbdd : BddBelow {p : ℝ | IsPriceRoot k w A p} := ⟨k, fun p hp => hp.1.le⟩
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- the root set is nonempty (intermediate value theorem)
  obtain ⟨p, hp⟩ : {p : ℝ | IsPriceRoot k w A p}.Nonempty := by
    set g : ℝ → ℝ := fun p => (p - k) * (1 - Real.exp (w - p) / A) with hg
    set p0 := max k (w - Real.log A) with hp0def
    set p1 := p0 + 2 + Real.log 2 with hp1def
    have hk0 : k ≤ p0 := le_max_left _ _
    have hw0 : w - Real.log A ≤ p0 := le_max_right _ _
    have hg0 : g p0 = 0 := by
      rcases le_total (w - Real.log A) k with hc | hc
      · have : p0 = k := max_eq_left hc
        simp [hg, this]
      · have hp0 : p0 = w - Real.log A := max_eq_right hc
        have : Real.exp (w - p0) = A := by rw [hp0, sub_sub_cancel, Real.exp_log hA]
        simp [hg, this, hA.ne']
    have hg1 : 1 ≤ g p1 := by
      have hk : 2 ≤ p1 - k := by linarith
      have he : Real.exp (w - p1) ≤ A / 2 := by
        have hle : w - p1 ≤ Real.log A - Real.log 2 := by linarith
        calc Real.exp (w - p1) ≤ Real.exp (Real.log A - Real.log 2) := Real.exp_le_exp.mpr hle
          _ = A / 2 := by rw [Real.exp_sub, Real.exp_log hA, Real.exp_log (by norm_num)]
      have hd : Real.exp (w - p1) / A ≤ 1 / 2 := by
        rw [div_le_iff₀ hA]; linarith
      show 1 ≤ (p1 - k) * (1 - Real.exp (w - p1) / A)
      nlinarith
    have hcont : ContinuousOn g (Set.Icc p0 p1) := by
      apply Continuous.continuousOn
      rw [hg]; fun_prop
    have hle : p0 ≤ p1 := by linarith
    obtain ⟨p, ⟨hp0, -⟩, hgp⟩ :=
      intermediate_value_Icc hle hcont ⟨by rw [hg0]; norm_num, hg1⟩
    have hne : p ≠ p0 := by
      rintro rfl; rw [hg0] at hgp; norm_num at hgp
    have hlt : p0 < p := lt_of_le_of_ne hp0 (Ne.symm hne)
    refine ⟨p, lt_of_le_of_lt hk0 hlt, ?_, hgp.symm⟩
    have hwl : w - p < Real.log A := by linarith
    calc Real.exp (w - p) < Real.exp (Real.log A) := Real.exp_lt_exp.mpr hwl
      _ = A := Real.exp_log hA
  have hφp : priceRoot k w A ≤ p := csInf_le hbdd hp
  obtain ⟨hk, -, heq⟩ := hp
  have he' : Real.exp (w - p) ≤ Real.exp (w - priceRoot k w A) :=
    Real.exp_le_exp.mpr (by linarith)
  have hAe : 1 ≤ A - Real.exp (w - p) := by linarith
  have hmul : (p - k) * (A - Real.exp (w - p)) = A := by
    have h2 : (p - k) * (1 - Real.exp (w - p) / A) * A = (p - k) * (A - Real.exp (w - p)) := by
      field_simp
    rw [← h2, ← heq, one_mul]
  have : p - k ≤ A := by nlinarith
  linarith
