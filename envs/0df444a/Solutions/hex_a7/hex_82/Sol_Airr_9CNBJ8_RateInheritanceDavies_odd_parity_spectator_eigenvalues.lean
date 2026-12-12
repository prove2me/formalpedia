-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.odd_parity_spectator_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:34:54.800561+00:00
-- url     : https://prove2.me/submissions/891269a4-168e-47cf-ad3e-76af300af406

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8
import Theorems.hex_42.hex_d7.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_add_comm
import Theorems.hex_11.hex_1e.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_add_right_neg
import Theorems.hex_20.hex_ae.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_mul_comm
import Theorems.hex_d1.hex_1b.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_mul_zero
import Theorems.hex_93.hex_bc.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_neg_mul
import Theorems.hex_89.hex_1f.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_neg_zero

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (gp gm : RatQ) :
    let act : RatQ → RatQ → RatQ × RatQ := fun a b => (-(gm * (a + b)), -(gp * (a + b)))
    act 1 (-1) = (0, 0) ∧
    act gm gp = (-(gp + gm) * gm, -(gp + gm) * gp) := by
  intro act; dsimp only [act]
  constructor
  · rw [RatQ.add_right_neg, RatQ.mul_zero, RatQ.mul_zero, RatQ.neg_zero]
  · rw [RatQ.add_comm gm gp, RatQ.neg_mul, RatQ.neg_mul, RatQ.mul_comm (gp + gm) gm,
        RatQ.mul_comm (gp + gm) gp]
