-- Prove2me | solution 1 for Noba2021.Bridges.zeroBarrierPathJordan
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:43:56.756376+00:00
-- url     : https://prove2.me/submissions/328d5a8c-ecc8-4026-89f8-9b68d6587bdd

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_48.hex_5a.Thm_Noba2021_Bridges_zeroBarrierVariationPair
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_1f.hex_22.Thm_Noba2021_Bridges_zeroPathExtendedVariation
import Theorems.hex_06.hex_20.Thm_Noba2021_Bridges_minimalVariationMutuallySingular
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (x : ℝ)
    (h0 : X 0 = 0) (hV : LocallyBoundedVariationOn X univ)
    (hX : ∀ t, ContinuousWithinAt X (Ici t) t) :
    let V := variationOnFromTo X univ 0
    let L := fun t => (V t + X t) / 2 + max x 0
    let R := fun t => (V t - X t) / 2 + max (-x) 0
    pathMeasure L ⟂ₘ pathMeasure R := by
  dsimp only
  let V := variationOnFromTo X univ 0
  let L (t : ℝ≥0) := (V t + X t)/2 + max x 0
  let R (t : ℝ≥0) := (V t - X t)/2 + max (-x) 0
  change pathMeasure L ⟂ₘ pathMeasure R
  obtain ⟨hl,hr,hl0,hr0,hlc,hrc,hbal,hsum⟩ :=
    Noba2021.Bridges.zeroBarrierVariationPair X x h0 hV hX
  obtain ⟨A,hA0,hA,hAm⟩ := Noba2021.Bridges.policyRegulatorStieltjes L hl hl0 hlc
  obtain ⟨B,hB0,hB,hBm⟩ := Noba2021.Bridges.policyRegulatorStieltjes R hr hr0 hrc
  let Y (s : ℝ) := if s < 0 then 0 else x + X s.toNNReal
  have he (s : ℝ) : Y s = A s - B s := by
    by_cases h : s < 0
    · simp [Y,h,hA0 s h,hB0 s h]
    · have hp := le_of_not_gt h
      have ha := hA s.toNNReal
      have hb := hB s.toNNReal
      rw [Real.coe_toNNReal s hp] at ha hb
      exact (if_neg h).trans ((hbal s.toNNReal).symm.trans (by rw [ha,hb]))
  have hAn := (Noba2021.Bridges.atomStieltjesBridge A hA0).2
  have hAc : A.measure (Iic (-1)) = 0 := by
    refine measure_mono_null (t := Iio 0) ?_ hAn
    intro s hs
    exact (show s ≤ (-1:ℝ) from hs).trans_lt (by norm_num)
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hmin (s : ℝ) (hs : (-1:ℝ) ≤ s) :
      eVariationOn Y (Icc (-1:ℝ) s) =
        ENNReal.ofReal (A s - A (-1) + (B s - B (-1))) := by
    rw [hA0 _ hc,hB0 _ hc,sub_zero,sub_zero]
    by_cases h : s < 0
    · rw [hA0 s h,hB0 s h,add_zero,ENNReal.ofReal_zero]
      have hY : EqOn Y (fun _ => (0:ℝ)) (Icc (-1:ℝ) s) :=
        fun u hu => if_pos (hu.2.trans_lt h)
      rw [eVariationOn.eq_of_eqOn hY]
      exact eVariationOn.constant_on (by rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩; rfl)
    · have hp := le_of_not_gt h
      have ha := hA s.toNNReal
      have hb := hB s.toNNReal
      have hv := Noba2021.Bridges.zeroPathExtendedVariation X x h0 hV s.toNNReal
      rw [Real.coe_toNNReal s hp] at ha hb hv
      rw [ha,hb,hsum]
      exact hv
  rw [← hAm,← hBm]
  exact Noba2021.Bridges.minimalVariationMutuallySingular Y A B (-1) he hAc hmin
