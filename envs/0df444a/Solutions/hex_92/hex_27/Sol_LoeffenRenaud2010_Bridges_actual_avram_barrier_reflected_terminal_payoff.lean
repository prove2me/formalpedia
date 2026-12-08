-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_barrier_reflected_terminal_payoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:19:23.67514+00:00
-- url     : https://prove2.me/submissions/82d6eae6-0760-4292-b135-666efddee97f

import Theorems.hex_75.hex_e2.Thm_Kyprianou_Ch08_StageB_avramBarrierReserveAndRuin_eq_reflectedSupExit
import Theorems.hex_74.hex_15.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_of_le
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q θ b x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) (w : Ω) :
    (let D := barrierStrategy X x b
     let t := ruinTime X x D w
     if t = ⊤ then 0 else
        Real.exp (-q*t.toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w)) =
      Real.exp (θ*b) * Kyprianou.Ch08.StageB.reflectedSupJointPayoff X.X q θ (b-x) b w := by
  let D := barrierStrategy X x b
  let T := ruinTime X x D w
  have H := Kyprianou.Ch08.StageB.avramBarrierReserveAndRuin_eq_reflectedSupExit X
    (b-x) b (sub_nonneg.mpr hxb) (sub_le_self b hx) w
  rw [show b-(b-x)=x by ring] at H
  have hD := (AvramDividend.Classical.barrierStrategy_admissibleLe_nonnegative_barrier
    X x b hx (hx.trans hxb)).1
  have hR (t : ℝ≥0) : rightLimit D t w = D t w :=
    AvramDividend.Classical.rightLimit_eq_of_monotone_right_continuous D w t (hD.1.2.1 w)
      (AvramDividend.Classical.barrierStrategy_right_continuous_of_le X x b hxb w t)
  have he : LoeffenRenaud2010.terminalSurplus X x D w =
      b - Kyprianou.Ch08.reflectAtSup X.X (b-x) T.toNNReal w := by
    change x + X.X T.toNNReal w - rightLimit D T.toNNReal w = _
    rw [hR]
    exact H.1 T.toNNReal
  change (if T = ⊤ then 0 else Real.exp (-q*T.toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w)) = _
  rw [he]
  unfold Kyprianou.Ch08.StageB.reflectedSupJointPayoff
  rw [← H.2]
  change _ = _ * (match T with
    | ⊤ => 0
    | (t : ℝ≥0) => Real.exp (-q*(t : ℝ) - θ*Kyprianou.Ch08.reflectAtSup X.X (b-x) t w))
  cases hT : T using ENNReal.recTopCoe with
  | top =>
      change (if (⊤ : ℝ≥0∞) = ⊤ then 0 else _) = Real.exp (θ*b) * 0
      simp
  | coe t =>
      simp only [ENNReal.coe_ne_top, if_false, ENNReal.coe_toReal, ENNReal.toNNReal_coe]
      rw [← Real.exp_add]
      congr 1
      ring
