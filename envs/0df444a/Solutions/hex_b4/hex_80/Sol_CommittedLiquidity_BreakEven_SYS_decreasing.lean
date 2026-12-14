-- Prove2me | solution 1 for CommittedLiquidity.BreakEven.SYS_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:01.104084+00:00
-- url     : https://prove2.me/submissions/c466c4b1-0f20-4bdf-8f12-978da363cfd6

import Mathlib
import Definitions.hex_24.hex_57.Def_CommittedLiquidity_BreakEven_Model

open CommittedLiquidity.BreakEven

theorem solution (p : Params) (hp : p.Standing) :
    StrictAntiOn p.SYS (Set.Ico p.Plow (p.q * p.D2)) := by
  intro P hP Q hQ hPQ
  rcases hp with ⟨hw, hr, hq1, hB, hBG, ha, ha1, hlower, hDF, hq, hbar⟩
  have hGD : p.θG < p.D2 := hlower .G
  have hG := hB.trans hBG
  have hD := hG.trans hGD
  have hq0 : 0 < p.q := lt_trans (by positivity) hq
  have hw' : 0 < p.D2 - p.F := by
    rw [Params.D2, add_sub_cancel_right]
    exact mul_pos hw (zero_lt_one.trans hr)
  have hD1 : p.D1 = p.q * (p.D2 - p.F) := by
    unfold Params.D1 Params.D2
    ring
  have hd : 0 < p.D1 := by rw [hD1]; exact mul_pos hq0 hw'
  have hdiff : p.D1 < p.D2 - p.F := by
    rw [hD1]
    exact mul_lt_of_lt_one_left hw' hq1
  have hL : p.D1 < p.Plow := by
    unfold Params.Plow
    linarith only [hdiff, hDF, hB]
  have hL0 := hd.trans hL
  have hP0 := hL0.trans_le hP.1
  have hQ0 := hP0.trans hPQ
  -- The uniform upper endpoint exceeds the maturity repayment.
  have htop : p.D2 < p.θbar := by
    have hLq := (hP.1.trans_lt hPQ).trans hQ.2
    have hden := sub_pos.mpr ((div_lt_one hL0).mpr hL)
    refine lt_trans ((lt_div_iff₀ hden).mpr ?_) hbar
    have hlt : p.D2 - p.F < p.D2 * (p.D1 / p.Plow) := by
      rw [← mul_div_assoc, lt_div_iff₀ hL0, hD1]
      calc
        _ < (p.D2 - p.F) * (p.q * p.D2) := mul_lt_mul_of_pos_left hLq hw'
        _ = _ := by ring
    linarith only [hlt]
  -- Increasing the price raises the positive denominator of the threshold.
  have hn : 0 < p.D2 - p.D1 := by linarith only [hdiff, hDF, hd]
  have hdenP : 0 < 1 - p.q * p.D1 / P :=
    sub_pos.mpr ((div_lt_one hP0).mpr
      ((mul_lt_of_lt_one_left hd hq1).trans (hL.trans_le hP.1)))
  have hinc : 1 - p.q * p.D1 / P < 1 - p.q * p.D1 / Q :=
    sub_lt_sub_left (div_lt_div_of_pos_left (mul_pos hq0 hd) hP0 hPQ) 1
  have ht : p.θstar Q < p.θstar P := div_lt_div_of_pos_left hn hdenP hinc
  have hQD : p.D2 < p.θstar Q := by
    apply (lt_div_iff₀ (hdenP.trans hinc)).mpr
    have hlt : p.D1 < p.D2 * (p.q * p.D1 / Q) := by
      rw [← mul_div_assoc, lt_div_iff₀ hQ0]
      calc
        _ < p.D1 * (p.q * p.D2) := mul_lt_mul_of_pos_left hQ.2 hd
        _ = _ := by ring
    linarith only [hlt]
  have hterm (x : ℝ) (hx : x < p.D2) :
      ((p.θstar Q - x) / (p.θbar - x)) ^ 2 <
      ((p.θstar P - x) / (p.θbar - x)) ^ 2 := by
    have hb := sub_pos.mpr (hx.trans htop)
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (sub_lt_sub_right ht x) hb)
      (div_pos (sub_pos.mpr (hx.trans hQD)) hb).le (by decide)
  exact add_lt_add (mul_lt_mul_of_pos_left (hterm p.θG hGD) ha)
    (mul_lt_mul_of_pos_left (hterm p.θB (hBG.trans hGD)) (sub_pos.mpr ha1))
