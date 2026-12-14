-- Prove2me | solution 1 for PrideGuilt.benchmark_optimum
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:07.408695+00:00
-- url     : https://prove2.me/submissions/c9bbdb7a-23db-4dd6-80d2-a9559059eb46

import Mathlib
import Definitions.hex_b5.hex_fd.Def_PrideGuilt_Standing
import Definitions.hex_e8.hex_46.Def_PrideGuilt_benchPrice
import Definitions.hex_9d.hex_93.Def_PrideGuilt_benchOpt

open PrideGuilt

theorem solution (P : Params) (hP : Standing P) :
    0 ≤ benchDemand P (benchPrice P) ∧
    (∀ p : ℝ, 0 ≤ benchDemand P p → benchProfit P p ≤ benchProfit P (benchPrice P)) ∧
    (∀ p : ℝ, 0 ≤ benchDemand P p → benchProfit P p = benchProfit P (benchPrice P) →
        p = benchPrice P) ∧
    benchOpt P = benchProfit P (benchPrice P) ∧
    benchProfit P (benchPrice P) = benchDemand P (benchPrice P) ^ 2 / P.b0 ∧
    benchDemand P (benchPrice P) ^ 2 / P.b0 = (1 - P.b1 * P.IG - P.b0 * P.cn) ^ 2 / (4 * P.b0) := by
  have hb := hP.b0_pos
  have hD : benchDemand P (benchPrice P) = (1 - P.b1 * P.IG - P.b0 * P.cn) / 2 := by
    unfold benchDemand benchPrice
    field_simp
    ring
  have hfeas : 0 ≤ benchDemand P (benchPrice P) := by
    rw [hD]
    exact div_nonneg hP.market (by norm_num)
  have hmargin : benchDemand P (benchPrice P) = P.b0 * (benchPrice P - P.cn) := by
    unfold benchDemand at hD ⊢
    linear_combination 2 * hD
  have hgap (p : ℝ) :
      benchProfit P (benchPrice P) - benchProfit P p = P.b0 * (p - benchPrice P) ^ 2 := by
    have hshift : benchDemand P p =
        benchDemand P (benchPrice P) - P.b0 * (p - benchPrice P) := by
      unfold benchDemand
      ring
    unfold benchProfit
    rw [hshift, hmargin]
    ring
  have hmax (p : ℝ) : benchProfit P p ≤ benchProfit P (benchPrice P) := by
    rw [← sub_nonneg, hgap]
    exact mul_nonneg hb.le (sq_nonneg _)
  refine ⟨hfeas, fun p _ => hmax p, ?_, ?_, ?_, ?_⟩
  · intro p _ heq
    have hz := hgap p
    rw [heq, sub_self] at hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz.symm).resolve_left hb.ne'))
  · unfold benchOpt
    apply IsGreatest.csSup_eq
    refine ⟨⟨benchPrice P, hfeas, rfl⟩, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact hmax p
  · unfold benchProfit
    rw [hmargin]
    field_simp
  · rw [hD]
    ring
