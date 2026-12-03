-- Prove2me | solution 1 for FZEchelon.NormalDemand.eq12_PL_integral
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:28.981171+00:00
-- url     : https://prove2.me/submissions/c420b4e2-5267-41c4-bc72-a1885a268265

import Mathlib
import Definitions.hex_d5.hex_30.Def_FZEchelon_NormalDemand_Model

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter Topology
open FZEchelon.NormalDemand FZEchelon.NormalDemand.Data

theorem solution (D : Data) (hσ : 0 < D.σ) (hhd : 0 < D.hd) (hhr : 0 < D.hr)
    (hpr : 0 < D.pr) (hL : 1 ≤ D.L) (hx : ∀ x, D.R D.xstar ≤ D.R x) :
    ∀ x : ℝ, D.PL x = ∫ t in Set.Ioi (x - D.xstar),
      (D.R (x - t) - D.R D.xstar) * D.f D.L t := by
  intro x
  have hLpos : (0 : ℝ) < D.L := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hsL : 0 < D.sd D.L := mul_pos (Real.sqrt_pos.2 hLpos) hσ
  have hv : Real.toNNReal ((D.sd D.L) ^ 2) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hsL))
  calc
    D.PL x = ∫ t, D.f D.L t * D.P (x - t) := by
      change (∫ t, D.P (x - t) ∂(gaussianReal (D.mean D.L)
        (Real.toNNReal ((D.sd D.L) ^ 2)))) = _
      rw [integral_gaussianReal_eq_integral_smul hv]
      simp only [smul_eq_mul, Data.f]
    _ = ∫ t, (Set.Ioi (x - D.xstar)).indicator
        (fun t => (D.R (x - t) - D.R D.xstar) * D.f D.L t) t := by
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by
        by_cases ht : x - D.xstar < t
        · have hp : ¬ D.xstar ≤ x - t := by linarith
          have hmem : t ∈ Set.Ioi (x - D.xstar) := ht
          rw [Set.indicator_of_mem hmem]
          simp only [Data.P, if_neg hp]
          ring
        · have hp : D.xstar ≤ x - t := by linarith
          have hmem : t ∉ Set.Ioi (x - D.xstar) := ht
          rw [Set.indicator_of_notMem hmem]
          simp only [Data.P, if_pos hp, mul_zero])
    _ = _ := integral_indicator measurableSet_Ioi
