-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.identified_mechanism_gives_branching
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:29:58.954298+00:00
-- url     : https://prove2.me/submissions/8ce93ac6-5b5f-4efb-9606-cc6f51e46149

import Theorems.hex_11.hex_dd.Thm_Kyprianou_Ch10_LampertiRepair_positive_population_laplace_factorization_gives_branching
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasIdentifiedMechanism Y T) : HasBranching Y := by
  obtain ⟨u,_,hL⟩ := hM
  apply Kyprianou.Ch10.LampertiRepair.positive_population_laplace_factorization_gives_branching Y
  intro t q x y _
  rw [hL,hL,hL]
  simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,NNReal.coe_add,
    mul_add,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
