-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:26:06.736699+00:00
-- url     : https://prove2.me/submissions/ba19a4ae-e76c-4671-84b8-e3433fe7012a

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Theorems.hex_76.hex_7c.Thm_RefractedLevy2010_Bridges_shiftedScaleOrigin
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    W 0 = if X.BoundedVariation then X.drift⁻¹ else 0 := by
  by_cases hB : X.BoundedVariation
  · rw [if_pos hB]
    exact Bridges.bvScaleOriginExact X q hq hB (lt_of_not_ge (fun hd => hX ⟨hB,hd⟩)) W hW
  · rw [if_neg hB]
    obtain ⟨Y,_,hσ,hν,hψ,_⟩ := Bridges.subtractDeterministicDrift X (-1)
    have hBY : ¬ Y.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using hB
    have hY : Standing Y 1 := ⟨zero_lt_one,fun h => (hBY h).elim⟩
    have hEq : (fun θ => Y.ψ θ - 1*θ) = X.ψ := by
      funext θ
      rw [hψ]
      ring
    have hV : IsScale (fun θ => Y.ψ θ-1*θ) q W := by
      rw [hEq]
      exact ⟨hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,fun θ hθ hqθ => by
        simpa only [neg_mul] using hW.2.2.2.2 θ hθ hqθ⟩
    exact (Bridges.shiftedScaleOrigin Y 1 q hY hq W hV).2 hBY
