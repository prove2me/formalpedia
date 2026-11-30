-- Prove2me | solution 1 for FoundationsML.ModelSelection.squared_hinge_loss_excess_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:32:29.433531+00:00
-- url     : https://prove2.me/submissions/d88eb871-7c2e-4596-bf53-99cdc83dc478

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_76.hex_1d.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_of_zero_le
import Theorems.hex_e6.hex_9c.Thm_FoundationsML_ModelSelection_squared_hinge_loss_surrogate_condition

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (hΦstar x) ≤
      PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u)
    (hΦstar_int : Integrable
      (fun x => PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      (ExpectedPhiLoss DX η (fun t => (max 0 (1 + t)) ^ 2) h -
        ExpectedPhiLoss DX η (fun t => (max 0 (1 + t)) ^ 2) hΦstar) ^ (1 / 2 : ℝ) := by
  have hh : ConvexOn ℝ Set.univ (fun t : ℝ => max 0 (1 + t)) := by
    refine (convexOn_const 0 convex_univ).sup ?_
    exact (convexOn_id convex_univ).add_const 1 |>.congr (fun t _ => by simp [add_comm])
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => (max 0 (1 + t)) ^ 2) :=
    hh.pow (fun t _ => le_max_left _ _) 2
  have hzero : ∀ w : ℝ, 0 ≤ w →
      (fun t : ℝ => (max 0 (1 + t)) ^ 2) 0 ≤ (fun t : ℝ => (max 0 (1 + t)) ^ 2) w := by
    intro w hw
    simp only [add_zero]
    rw [max_eq_right (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by linarith)]
    nlinarith
  have key := convex_surrogate_bound_of_zero_le DX η hη_meas hη (fun t => (max 0 (1 + t)) ^ 2) hconv hzero
    hΦstar hΦstar_meas hΦstar_min hΦstar_int 2 (1 / 2) (by norm_num) (by norm_num)
    (fun x => squared_hinge_loss_surrogate_condition η x (hη x) (hΦstar x) (hΦstar_min x))
    h hh_meas hh_int
  norm_num at key
  linarith
