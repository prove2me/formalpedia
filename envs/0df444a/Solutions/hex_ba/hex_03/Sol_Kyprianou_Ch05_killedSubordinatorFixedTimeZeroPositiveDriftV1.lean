-- Prove2me | solution 1 for Kyprianou.Ch05.killedSubordinatorFixedTimeZeroPositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:55.070246+00:00
-- url     : https://prove2.me/submissions/e7194fcd-d7c4-4872-aecc-65bb5cb1372a

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_76.hex_43.Thm_Kyprianou_Ch05_nonnegativeLaplaceZeroAtomOfVanishingV1
import Theorems.hex_bf.hex_3b.Thm_Kyprianou_Ch05_killedLaplaceExponentDriftLowerBoundV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hd : 0 < d) (t : NNReal) (ht : 0 < t) :
    P {w | Y t w = 0} = 0  := by
  let c := Real.exp (-(t : ℝ)*d)
  have hc : 0 ≤ c := Real.exp_nonneg _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (NNReal.coe_pos.mpr ht)) hd)
  have hnon : ∀ᵐ w ∂P, 0 ≤ Y t w := by
    filter_upwards [hKilled.1.2] with w hm
    rw [← congrFun hKilled.1.1.start_zero w]
    exact hm bot_le
  refine nonnegativeLaplaceZeroAtomOfVanishingV1 P (Y t)
    (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1 t) hnon c hc hc1 ?_
  intro n
  rw [hLaplaceLaw t n (by positivity)]
  dsimp [c]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hb := killedLaplaceExponentDriftLowerBoundV1 eta d Pi Phi hTriplet n (by positivity)
  have hsub : d*(n:ℝ) ≤ Phi n - eta := by linarith
  calc
    _ ≤ -(t:ℝ)*(d*(n:ℝ)) :=
      mul_le_mul_of_nonpos_left hsub (neg_nonpos.mpr (NNReal.coe_nonneg t))
    _ = _ := by ring
