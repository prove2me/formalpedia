-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.matMul_id_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:24:59.287656+00:00
-- url     : https://prove2.me/submissions/5909b221-737d-4eab-9ab6-4619b67f24c9

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_45.hex_7c.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_one_mul
import Theorems.hex_71.hex_66.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_zero_mul
import Theorems.hex_c0.hex_af.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_congr
import Theorems.hex_94.hex_2e.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_delta_right

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {m n : Nat} (A : MatQ m n) : matMul (matId m) A ≈ₘ A := by
  intro i j
  unfold matMul matId
  have hc : ∀ r : Fin m, (if i = r then (1 : RatQ) else 0) * A r j
          ≈ (if r = i then A r j else 0) := by
    intro r
    by_cases h : r = i
    · subst h; simp [RatQ.one_mul]
    · have h' : i ≠ r := Ne.symm h
      simp [h, h', RatQ.zero_mul]
  exact RatQ.equiv_trans (finSum_congr hc) (finSum_delta_right i (fun r => A r j))
