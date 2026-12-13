-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedScaleInteriorLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:00:05.784977+00:00
-- url     : https://prove2.me/submissions/514f8878-cdb1-40b9-9e0d-e517e2afcca8

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_4f.hex_16.Thm_RefractedLevy2010_Bridges_classicalScaleRatioMonotone
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_0d.hex_71.Thm_RefractedLevy2010_Bridges_antitoneIncrementsLipschitz

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0)) (q : ℝ) (hq : 0 ≤ q)
    (W₀ : ℝ → ℝ) (hW : IsScaleFunction X q W₀)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => W₀ (c₀+x)) (Icc a b) := by
  let W (x : ℝ) := W₀ (c₀+x)
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < W x :=
    RefractedLevy2010.Bridges.scalePositiveOnInterior X hX q hq W₀ hW _ (by linarith)
  have hMW : MonotoneOn W (Ici 0) := by
    intro x hx y hy hxy
    exact hW.2.2.2.1 (mem_Ici.mpr (add_nonneg hc₀.le hx))
      (mem_Ici.mpr (add_nonneg hc₀.le hy)) (add_le_add_right hxy c₀)
  let g (x : ℝ) := Real.log (W x)
  have hmon : MonotoneOn g (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.log_le_log (hpos x hx) (hMW hx hy hxy)
  have hdec (x y h : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hh : 0 ≤ h) :
      g (y+h)-g y ≤ g (x+h)-g x := by
    by_cases h0 : h = 0
    · simp [h0]
    have h' := lt_of_le_of_ne hh (Ne.symm h0)
    have hy := hx.trans hxy
    have H := RefractedLevy2010.Bridges.classicalScaleRatioMonotone X
      hX q hq W₀ hW h h'
      (mem_Ici.mpr (add_nonneg hc₀.le hx)) (mem_Ici.mpr (add_nonneg hc₀.le hy))
      (add_le_add_right hxy c₀)
    have H : W x / W (x+h) ≤ W y / W (y+h) := by
      simpa only [W,add_assoc] using H
    have Hlog := Real.log_le_log (div_pos (hpos x hx) (hpos _ (add_nonneg hx hh))) H
    rw [Real.log_div (hpos x hx).ne' (hpos _ (add_nonneg hx hh)).ne',
      Real.log_div (hpos y hy).ne' (hpos _ (add_nonneg hy hh)).ne'] at Hlog
    dsimp [g]
    linarith
  let c := 2*(g b-g 0)/a
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
      (hmon (mem_Ici.mpr le_rfl) (mem_Ici.mpr (ha.le.trans hab)) (ha.le.trans hab)))) ha.le
  have hM : 0 ≤ W b := (hpos b (ha.le.trans hab)).le
  refine ⟨⟨W b*c,mul_nonneg hM hc⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  suffices H : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      dist (W x) (W y) ≤ W b*c*dist x y by
    intro x hx y hy
    rcases le_total x y with h|h
    · exact H x hx y hy h
    · rw [dist_comm (W x),dist_comm x]
      exact H y hy x hx h
  intro x hx y hy hxy
  have hx0 := ha.le.trans hx.1
  have hy0 := ha.le.trans hy.1
  have hWxy := hMW (mem_Ici.mpr hx0) (mem_Ici.mpr hy0) hxy
  have hGxy := hmon (mem_Ici.mpr hx0) (mem_Ici.mpr hy0) hxy
  have hWyb := hMW (mem_Ici.mpr hy0) (mem_Ici.mpr (ha.le.trans hab)) hy.2
  have hD : g y-g x ≤ c * (y-x) := by
    have H := RefractedLevy2010.Bridges.antitoneIncrementsLipschitz g hmon hdec a b ha hab y hy x hx
    simpa only [abs_of_nonneg (sub_nonneg.mpr hGxy),abs_of_nonneg (sub_nonneg.mpr hxy),c] using H
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hpos x hx0) (hpos y hy0))
  rw [Real.log_div (hpos x hx0).ne' (hpos y hy0).ne'] at hlog
  have hB : W y-W x ≤ W y*(g y-g x) := by
    have H := mul_le_mul_of_nonneg_right hlog (hpos y hy0).le
    have hR : (W x / W y-1)*W y = W x-W y := by
      rw [sub_mul,div_mul_cancel₀ _ (hpos y hy0).ne',one_mul]
    rw [hR] at H
    dsimp [g]
    linarith [show (Real.log (W x)-Real.log (W y))*W y = -(W y*(Real.log (W y)-Real.log (W x))) by ring]
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hWxy),abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,neg_sub]
  calc
    W y-W x ≤ W y*(g y-g x) := hB
    _ ≤ W b*(g y-g x) := mul_le_mul_of_nonneg_right hWyb (sub_nonneg.mpr hGxy)
    _ ≤ W b*(c*(y-x)) := mul_le_mul_of_nonneg_left hD hM
    _ = _ := by ring
