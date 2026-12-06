-- Prove2me | solution 1 for Kyprianou.Ch09.Games.zeroDiscountPutPremiumAtStrikeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:53:31.526131+00:00
-- url     : https://prove2.me/submissions/ba4a5be4-91a6-476f-a3a1-aef91b0bb276

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

set_option autoImplicit false
open Set MeasureTheory
open Kyprianou.Ch09.B1

/-- The high-regime American put premium is largest at the strike. The
nonincreasing candidate is supplied by its independent American-put identity. -/
theorem solution (K p r : ℝ) (W ψ : ℝ → ℝ)
    (hK : 0 < K) (hp : 0 < p) (hpr : p ≤ r)
    (hW : IsScale ψ 0 W)
    (hAnti : Antitone (fun x : ℝ => putGameCandidate K r
      (gameLowerBarrier K p r) x W)) :
    let critical := gameCriticalPenalty K p r W
    0 ≤ critical ∧ ∀ x : ℝ, putGameCandidate K r (gameLowerBarrier K p r) x W ≤
      putGain K x + critical := by
  intro critical
  let z := gameLowerBarrier K p r
  let l := Real.log K
  let f := fun y : ℝ => Real.exp (-y) * W y
  let J := fun t : ℝ => ∫ y in (0 : ℝ)..t, f y
  have hr := hp.trans_le hpr
  have hl : 0 ≤ l - z := by
    change 0 ≤ Real.log K - gameLowerBarrier K p r
    rw [gameLowerBarrier_log_identity K p r hK hp hr]
    exact Real.log_nonneg ((le_div_iff₀ hp).2 (by simpa using hpr))
  have hcrit : critical = K * r * J (l-z) := by
    change gameCriticalPenalty K p r W = K * r * J (l-z)
    rw [gameCriticalPenalty_eq_at_lower_barrier K p r W hK hp hr]
    rfl
  have hfn (y : ℝ) : 0 ≤ f y := by
    rcases lt_or_ge y 0 with h | h
    · simp [f, hW.1 y h]
    · exact mul_nonneg (Real.exp_nonneg _) (hW.2.1 y h)
  have hJ0 : 0 ≤ J (l-z) := by
    unfold J
    exact intervalIntegral.integral_nonneg_of_forall hl hfn
  have hc : 0 ≤ critical := by
    rw [hcrit]
    exact mul_nonneg (mul_nonneg hK.le hr.le) hJ0
  have hVstrike : putGameCandidate K r z l W = critical := by
    change K - Real.exp (Real.log K) + r * Real.exp (Real.log K) * J (l-z) = _
    rw [Real.exp_log hK, hcrit]
    ring
  refine ⟨hc, ?_⟩
  intro x
  change putGameCandidate K r z x W ≤ putGain K x + critical
  rcases le_or_gt l x with hx|hx
  · have h0 : putGain K x = 0 := by
      have he : K ≤ Real.exp x := (Real.exp_log hK) ▸ Real.exp_le_exp.mpr hx
      exact max_eq_right (sub_nonpos.mpr he)
    rw [h0, zero_add, ← hVstrike]
    exact hAnti hx
  · have he : Real.exp x ≤ K := (Real.exp_log hK) ▸ Real.exp_le_exp.mpr hx.le
    have hG : putGain K x = K - Real.exp x := max_eq_left (sub_nonneg.mpr he)
    have hJ : J (x-z) ≤ J (l-z) := by
      rcases le_or_gt 0 (x-z) with h|h
      · have hxl : x-z ≤ l-z := sub_le_sub_right hx.le _
        have hcont : ContinuousOn f (Ici (0 : ℝ)) :=
          (Real.continuous_exp.comp continuous_neg).continuousOn.mul hW.2.2.1
        have h0 : IntervalIntegrable f volume 0 (x-z) :=
          (hcont.mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc h
        have h1 : IntervalIntegrable f volume (x-z) (l-z) :=
          (hcont.mono (fun _ ht => h.trans ht.1)).intervalIntegrable_of_Icc hxl
        unfold J
        rw [← intervalIntegral.integral_add_adjacent_intervals h0 h1]
        exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hxl hfn)
      · have hneg : J (x-z) ≤ 0 := by
          unfold J
          rw [intervalIntegral.integral_symm]
          exact neg_nonpos.mpr (intervalIntegral.integral_nonneg_of_forall h.le hfn)
        exact hneg.trans hJ0
    rw [hG, hcrit]
    change K - Real.exp x + r * Real.exp x * J (x-z) ≤
      K - Real.exp x + K * r * J (l-z)
    have hProd : r * Real.exp x * J (x-z) ≤ K * r * J (l-z) := by
      calc
        r * Real.exp x * J (x-z) ≤ r * Real.exp x * J (l-z) :=
          mul_le_mul_of_nonneg_left hJ (mul_nonneg hr.le (Real.exp_nonneg _))
        _ ≤ K * r * J (l-z) := by
          rw [mul_comm K r]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hr.le) hJ0
    linarith
