-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.birkhoff_hopf_quadratic_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:31:25.755594+00:00
-- url     : https://prove2.me/submissions/93f485f8-beda-4c67-8832-cd59243f3851

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_75.hex_a9.Thm_HypercubeBirkhoffGapV3_sq_nonneg

open HypercubeBirkhoffGapV3

theorem solution
    (kn kd R x y : Int)
    (hkd : 0 < kd) (hk : kd ≤ kn) (hR : 0 < R) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hxR : x ≤ R) :
    let d := x - y
    let s := x + y - R
    4 * (kn * kn * (R - x) * y - kd * kd * x * (R - y)) =
      (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) -
      (kn * kn - kd * kd) * (s * s) ∧
    (kd * kd * x * (R - y) ≤ kn * kn * (R - x) * y → (kn + kd) * d ≤ (kn - kd) * R) ∧
    (kd * kd * x * (R - y) < kn * kn * (R - x) * y → (kn + kd) * d < (kn - kd) * R) := by
  intro d s
  have hid : 4 * (kn * kn * (R - x) * y - kd * kd * x * (R - y)) =
      (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) -
      (kn * kn - kd * kd) * (s * s) := by
    dsimp only [d, s]; grind
  have hkn_nn : 0 ≤ kn := by omega
  have hkdiff : 0 ≤ kn * kn - kd * kd := by
    have hm := Int.mul_nonneg (by omega : 0 ≤ kn - kd) (by omega : 0 ≤ kn + kd)
    have hfac : kn * kn - kd * kd = (kn - kd) * (kn + kd) := by grind
    omega
  have hs2 : 0 ≤ s * s := sq_nonneg s
  have hdrop : 0 ≤ (kn * kn - kd * kd) * (s * s) := Int.mul_nonneg hkdiff hs2
  have hA_nn : 0 ≤ kn * (R - d) := Int.mul_nonneg hkn_nn (by omega)
  have hB_pos : 0 < kd * (R + d) := Int.mul_pos hkd (by omega)
  have hsum_pos : 0 < kn * (R - d) + kd * (R + d) := by omega
  refine ⟨hid, ?_, ?_⟩
  · intro hle
    have hsq_le : (kd * (R + d)) * (kd * (R + d)) ≤ (kn * (R - d)) * (kn * (R - d)) := by omega
    have hfac : (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) =
        (kn * (R - d) - kd * (R + d)) * (kn * (R - d) + kd * (R + d)) := by grind
    have hdiff_nn : 0 ≤ kn * (R - d) - kd * (R + d) := by
      by_cases h : 0 ≤ kn * (R - d) - kd * (R + d)
      · exact h
      · have hneg : 0 < -(kn * (R - d) - kd * (R + d)) := by omega
        have hprod := Int.mul_pos hneg hsum_pos
        have heq : (-(kn * (R - d) - kd * (R + d))) * (kn * (R - d) + kd * (R + d)) =
            -((kn * (R - d) - kd * (R + d)) * (kn * (R - d) + kd * (R + d))) := by grind
        omega
    have hlin : kn * (R - d) - kd * (R + d) = (kn - kd) * R - (kn + kd) * d := by grind
    omega
  · intro hlt
    have hsq_lt : (kd * (R + d)) * (kd * (R + d)) < (kn * (R - d)) * (kn * (R - d)) := by omega
    have hfac : (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) =
        (kn * (R - d) - kd * (R + d)) * (kn * (R - d) + kd * (R + d)) := by grind
    have hdiff_pos : 0 < kn * (R - d) - kd * (R + d) := by
      by_cases h : 0 < kn * (R - d) - kd * (R + d)
      · exact h
      · have hnn : 0 ≤ -(kn * (R - d) - kd * (R + d)) := by omega
        have hprod := Int.mul_nonneg hnn (by omega : 0 ≤ kn * (R - d) + kd * (R + d))
        have heq : (-(kn * (R - d) - kd * (R + d))) * (kn * (R - d) + kd * (R + d)) =
            -((kn * (R - d) - kd * (R + d)) * (kn * (R - d) + kd * (R + d))) := by grind
        omega
    have hlin : kn * (R - d) - kd * (R + d) = (kn - kd) * R - (kn + kd) * d := by grind
    omega
