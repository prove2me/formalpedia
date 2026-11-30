-- Prove2me | solution 1 for sqrtEntropy_intervalIntegrable_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:28.420861+00:00
-- url     : https://prove2.me/submissions/2652d242-9a5f-461d-a5f8-b50c9160f289

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_6a.hex_d9.Thm_sqrtEntropy_anti_eps_of_totallyBounded

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} (hs : TotallyBounded s)
    {a b : ℝ} (ha : 0 < min a b) :
    IntervalIntegrable (fun x => sqrtEntropy x s) MeasureTheory.volume a b := by
  have ha_pos : 0 < a := lt_of_lt_of_le ha (min_le_left a b)
  have hb_pos : 0 < b := lt_of_lt_of_le ha (min_le_right a b)
  have h_anti : AntitoneOn (fun x => sqrtEntropy x s) (Set.uIcc a b) := by
    rw [Set.uIcc_eq_union]
    intro x hx y hy hxy
    have hx_pos : 0 < x := by
      cases hx with
      | inl hx => exact lt_of_lt_of_le ha_pos hx.1
      | inr hx => exact lt_of_lt_of_le hb_pos hx.1
    exact sqrtEntropy_anti_eps_of_totallyBounded hx_pos hxy hs
  have h_int : IntegrableOn (fun x => sqrtEntropy x s) (Set.uIcc a b) volume :=
    AntitoneOn.integrableOn_isCompact isCompact_uIcc h_anti
  exact h_int.intervalIntegrable
