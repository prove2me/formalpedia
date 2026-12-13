-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvScaleDerivativePrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:04:35.066515+00:00
-- url     : https://prove2.me/submissions/2a26f374-ee7e-4bc0-9190-e9b7d73b16a9

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_0f.hex_a2.Thm_RefractedLevy2010_Bridges_bvScaleInteriorLipschitz
import Theorems.hex_2d.hex_4a.Thm_RefractedLevy2010_Bridges_monotoneDerivativePrimitive
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    IntegrableOn (fun s => deriv W (m+s)) (Ioc 0 t) ∧
      (∫ s in Ioc (0 : ℝ) t, deriv W (m+s)) = W (m+t) - W m := by
  let Y : SpectrallyNegativeLevy P 𝓕.rightCont := {
    X with
    adapted := fun s => (X.adapted s).mono (𝓕.le_rightCont s) le_rfl
    indepIncrements := fun s u h => levy_indepIncrements_rightCont X s u h }
  have hWY : IsScaleFunction Y q W := hW
  have hWmon : Monotone W := by
    intro x y hxy
    by_cases hy : y < 0
    · rw [hW.1 x (hxy.trans_lt hy), hW.1 y hy]
    by_cases hx : x < 0
    · rw [hW.1 x hx]
      exact hW.2.1 y (le_of_not_gt hy)
    exact hW.2.2.2.1 (mem_Ici.mpr (le_of_not_gt hx)) (mem_Ici.mpr (le_of_not_gt hy)) hxy
  let f : ℝ → ℝ := fun s => W (m+s)
  have hf : Monotone f := fun x y h => hWmon (add_le_add_right h m)
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    have hT : MapsTo (fun s : ℝ => m+s) (Ici 0) (Ici 0) := fun s hs => add_nonneg hm hs
    simpa [f, Function.comp_def] using (hW.2.2.1 (m+0) (mem_Ici.mpr (add_nonneg hm (le_refl 0)))).comp
      ((continuous_const.add continuous_id).continuousWithinAt) hT
  have hlip (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
    obtain ⟨K,hK⟩ := RefractedLevy2010.Bridges.bvScaleInteriorLipschitz Y hBV hd q hq W hWY
      (m+a) (m+b) (add_pos_of_nonneg_of_pos hm ha) (add_le_add_right hab m)
    refine ⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    have h := hK.dist_le_mul (x := m+x) (y := m+y) (show m+x ∈ Icc (m+a) (m+b) from
      ⟨add_le_add_right hx.1 m,add_le_add_right hx.2 m⟩)
      (show m+y ∈ Icc (m+a) (m+b) from ⟨add_le_add_right hy.1 m,add_le_add_right hy.2 m⟩)
    simpa only [f,dist_add_left] using h
  have hD : deriv f = fun s => deriv W (m+s) := by
    funext s
    dsimp [f]
    exact deriv_comp_const_add W m s
  simpa only [hD,f,add_zero] using
    RefractedLevy2010.Bridges.monotoneDerivativePrimitive f hf hc hlip t ht
