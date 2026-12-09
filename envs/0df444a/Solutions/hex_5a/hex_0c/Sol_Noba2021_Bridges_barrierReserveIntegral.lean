-- Prove2me | solution 1 for Noba2021.Bridges.barrierReserveIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:44:29.26856+00:00
-- url     : https://prove2.me/submissions/40588f67-e2ec-4bc5-ab20-74425be1b782

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a8.hex_b1.Thm_Noba2021_Bridges_monotoneSecantIntegral
import Theorems.hex_28.hex_b5.Thm_Noba2021_Bridges_barrierPairDiscountExpectation
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q a x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    VL M q y a - VL M q x a = ∫ u in x..y, phiUp M q a u ∧
    VR M q x a - VR M q y a = ∫ u in x..y, phiDown M q a u := by
  obtain ⟨hu,hd⟩ := Noba2021.Bridges.exitPayoffsMonotone M q a hq.le
  have hneg : Monotone (fun u => -phiDown M q a u) := fun _ _ hab => neg_le_neg (hd hab)
  have H₁ := Noba2021.Bridges.monotoneSecantIntegral (fun z => VL M q z a)
    (phiUp M q a) x y hxy hu (fun b hb c hc hbc =>
      (Noba2021.Bridges.barrierPairDiscountExpectation M hM q a b c hq ha
        (hx.trans hb.1) hbc (hc.2.trans hy)).1)
  have H₂ := Noba2021.Bridges.monotoneSecantIntegral (fun z => VR M q z a)
    (fun z => -phiDown M q a z) x y hxy hneg (fun b hb c hc hbc => by
      have hh := (Noba2021.Bridges.barrierPairDiscountExpectation M hM q a b c hq ha
        (hx.trans hb.1) hbc (hc.2.trans hy)).2
      constructor <;> simp only [mul_neg] <;> linarith [hh.1,hh.2])
  rw [intervalIntegral.integral_neg] at H₂
  exact ⟨H₁,by linarith⟩
