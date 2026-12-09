-- Prove2me | solution 1 for Noba2021.Bridges.widthDerivativeFromSqueeze
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:49:42.688685+00:00
-- url     : https://prove2.me/submissions/71e88557-5dc7-457d-bb6d-637273067aed

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ea.hex_ba.Thm_Noba2021_Bridges_lowerExitDiscountRightContinuous
import Theorems.hex_60.hex_b5.Thm_Noba2021_Bridges_drawdownDiscountRightLevelContinuous
import Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    let den (b : ℝ) := 1-nu M q b*nuX M q 0 b
    let l (b : ℝ) := nuX M q x b / den b
    let r (b : ℝ) := nuX M q x b*nu M q b / den b
    (∀ ε > 0, l (a+ε) ≤ (VL M q x a-VL M q x (a+ε))/ε ∧
       (VL M q x a-VL M q x (a+ε))/ε ≤ l a ∧
       r (a+ε) ≤ (VR M q x a-VR M q x (a+ε))/ε ∧
       (VR M q x a-VR M q x (a+ε))/ε ≤ r a) →
    0 < den a ∧
    Tendsto (fun ε : ℝ => (VL M q x (a+ε)-VL M q x a)/ε) (𝓝[>]0) (𝓝 (-l a)) ∧
    Tendsto (fun ε : ℝ => (VR M q x (a+ε)-VR M q x a)/ε) (𝓝[>]0) (𝓝 (-r a)) := by
  dsimp only
  intro H
  let den (b : ℝ) := 1-nu M q b*nuX M q 0 b
  let l (b : ℝ) := nuX M q x b/den b
  let r (b : ℝ) := nuX M q x b*nu M q b/den b
  have hn := Noba2021.Bridges.drawdownDiscountRightLevelContinuous M q hq a
  have h₀ := Noba2021.Bridges.lowerExitDiscountRightContinuous M q 0 a hq
  have hx := Noba2021.Bridges.lowerExitDiscountRightContinuous M q x a hq
  have hD : ContinuousWithinAt den (Ioi a) a := continuousWithinAt_const.sub (hn.mul h₀)
  have hpos : 0 < den a := (Noba2021.Bridges.discountedBarrierDenominator M q a hq ha).2.2.2
  have hl : ContinuousWithinAt l (Ioi a) a := hx.div hD hpos.ne'
  have hr : ContinuousWithinAt r (Ioi a) a := (hx.mul hn).div hD hpos.ne'
  have ht : Tendsto (fun ε : ℝ => a+ε) (𝓝[>]0) (𝓝[>]a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous (fun ε : ℝ => a+ε) := continuous_const.add continuous_id
      simpa only [add_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      exact lt_add_of_pos_right _ hε
  have hp : ∀ᶠ ε : ℝ in 𝓝[>]0, 0 < ε := self_mem_nhdsWithin
  have hL : Tendsto (fun ε : ℝ => (VL M q x a-VL M q x (a+ε))/ε) (𝓝[>]0) (𝓝 (l a)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.tendsto.comp ht) tendsto_const_nhds
      (hp.mono (fun ε hε => (H ε hε).1))
      (hp.mono (fun ε hε => (H ε hε).2.1))
  have hR : Tendsto (fun ε : ℝ => (VR M q x a-VR M q x (a+ε))/ε) (𝓝[>]0) (𝓝 (r a)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr.tendsto.comp ht) tendsto_const_nhds
      (hp.mono (fun ε hε => (H ε hε).2.2.1))
      (hp.mono (fun ε hε => (H ε hε).2.2.2))
  refine ⟨hpos,?_,?_⟩
  · have he : (fun ε : ℝ => (VL M q x (a+ε)-VL M q x a)/ε) =
        fun ε : ℝ => -((VL M q x a-VL M q x (a+ε))/ε) := by
      funext ε; ring
    rw [he]
    exact hL.neg
  · have he : (fun ε : ℝ => (VR M q x (a+ε)-VR M q x a)/ε) =
        fun ε : ℝ => -((VR M q x a-VR M q x (a+ε))/ε) := by
      funext ε; ring
    rw [he]
    exact hR.neg
