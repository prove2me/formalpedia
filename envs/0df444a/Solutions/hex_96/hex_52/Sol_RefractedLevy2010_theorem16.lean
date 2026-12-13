-- Prove2me | solution 1 for RefractedLevy2010.theorem16
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:57:41.694238+00:00
-- url     : https://prove2.me/submissions/cade9c52-6572-4338-a61a-6c726e4cbad3

import Theorems.hex_bb.hex_b2.Thm_RefractedLevy2010_Bridges_bvShiftedJumpConvolution
import Theorems.hex_76.hex_7c.Thm_RefractedLevy2010_Bridges_shiftedScaleOrigin
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (m u v : ℝ) (hm : 0 ≤ m) (hmu : m ≤ u) (huv : u ≤ v) :
    (∫ s in Ioi (0 : ℝ),
      (∫ y in Iio (-s), W (s+y+m) ∂X.ν) *
        (V (v-m-s) / V (v-m) * V (u-m) - V (u-m-s))) =
      -V (u-m) / V (v-m) * w W V δ m v 0 + w W V δ m u 0 := by
  let J (s : ℝ) := ∫ y in Iio (-s), W (s+y+m) ∂X.ν
  obtain ⟨hvI,hv⟩ := RefractedLevy2010.Bridges.bvShiftedJumpConvolution X δ hδ hBV q hq W V hW hV m v hm (hmu.trans huv)
  obtain ⟨huI,hu⟩ := RefractedLevy2010.Bridges.bvShiftedJumpConvolution X δ hδ hBV q hq W V hW hV m u hm hmu
  have hV0 : V 0 ≠ 0 := fun h => ((RefractedLevy2010.Bridges.shiftedScaleOrigin X δ q hδ hq V hV).1 h) hBV
  have hV0' : 0 < V 0 := lt_of_le_of_ne (hV.2.1 0 le_rfl) hV0.symm
  have hpos : 0 < V (v-m) := hV0'.trans_le
    (hV.2.2.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sub_nonneg.mpr (hmu.trans huv)))
      (sub_nonneg.mpr (hmu.trans huv)))
  let c := V (u-m) / V (v-m)
  have hvI' : IntegrableOn (fun s => c * (J s * V (v-m-s))) (Ioi 0) := hvI.const_mul c
  change (∫ s in Ioi (0 : ℝ), J s *
      (V (v-m-s) / V (v-m) * V (u-m) - V (u-m-s))) = _
  have he :
      (fun s => J s * (V (v-m-s) / V (v-m) * V (u-m) - V (u-m-s))) =
        (fun s => c * (J s * V (v-m-s)) - J s * V (u-m-s)) := by
    funext s
    dsimp [c]
    ring
  rw [he,integral_sub hvI' huI,integral_const_mul,hv,hu]
  have hc : c * V (v-m) = V (u-m) := div_mul_cancel₀ _ hpos.ne'
  have hh : c * ((X.drift-δ)*W m*V (v-m)) = (X.drift-δ)*W m*V (u-m) := by
    rw [mul_comm _ (V (v-m)),← mul_assoc, hc]
    ring
  rw [mul_sub,hh]
  dsimp only [c]
  ring
