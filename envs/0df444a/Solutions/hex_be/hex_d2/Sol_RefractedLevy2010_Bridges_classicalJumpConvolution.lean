-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalJumpConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:18:19.459921+00:00
-- url     : https://prove2.me/submissions/c43ba86e-3e9a-4bcd-9496-c7458dd18524

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_a1.hex_73.Thm_RefractedLevy2010_Bridges_completedSpectrallyNegativeDriver
import Theorems.hex_1e.hex_d5.Thm_RefractedLevy2010_Bridges_completeRightFiltration
import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Theorems.hex_35.hex_76.Thm_RefractedLevy2010_Bridges_classicalUpperRestartInner
import Theorems.hex_15.hex_d6.Thm_RefractedLevy2010_Bridges_classicalInnerMarkConvolution

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    (∫ s in Ioc (0 : ℝ) t, (∫ y in Iio (-s), W (s+y+m) ∂X.ν)*W (t-s)) =
      X.drift*W m*W t - W (m+t) := by
  have h0 := Bridges.bvScaleOriginExact X q hq hBV hd W hW
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht]
    simp only [Ioc_self,Measure.restrict_empty,integral_zero_measure,add_zero]
    rw [h0]
    field_simp
    <;> ring
  have hPos (x : ℝ) (hx : 0 ≤ x) : 0 < W x := by
    have H := hW.2.2.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    rw [h0] at H
    exact (inv_pos.mpr hd).trans_le H
  obtain ⟨G,Y,hσ,hν,hψ,hdY⟩ := Bridges.completedSpectrallyNegativeDriver X
  obtain ⟨F,hFR,Y',_,hC,_,hσ',hν',hψ',hdY'⟩ := Bridges.completeRightFiltration Y
    (fun A hA => NullMeasurableSet.of_null hA)
  letI : F.IsRightContinuous := hFR
  have hνY : Y'.ν = X.ν := hν'.trans hν
  have hσY : Y'.σ = X.σ := hσ'.trans hσ
  have hψY : Y'.ψ = X.ψ := hψ'.trans hψ
  have hdY'' : Y'.drift = X.drift := hdY'.trans hdY
  have hBVY : Y'.BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation at *
    simpa only [hνY,hσY] using hBV
  have hd' : 0 < Y'.drift := hdY'' ▸ hd
  have hWY : IsScaleFunction Y' q W := by
    simpa only [IsScaleFunction,hψY] using hW
  have hYnon : ¬ (Y'.BoundedVariation ∧ Y'.drift ≤ 0) := fun H => hd'.not_ge H.2
  have hs := Bridges.classicalUpperRestartInner Y' hYnon q hq W hWY m t hm ht
  have hj := Bridges.classicalInnerMarkConvolution Y' hC hBVY hd' q hq W hWY m t hm ht
  dsimp only at hs hj
  rw [hj,hνY,h0] at hs
  have htW := (hPos t ht.le).ne'
  have hmtW := (hPos (m+t) (add_nonneg hm ht.le)).ne'
  field_simp [htW,hmtW,hd.ne'] at hs
  linarith
