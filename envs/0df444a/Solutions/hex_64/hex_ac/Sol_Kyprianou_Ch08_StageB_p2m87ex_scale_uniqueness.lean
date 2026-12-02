-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T11:22:40.138859+00:00
-- url     : https://prove2.me/submissions/dc5d88b6-efad-403a-a63a-1ac080d09401

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (b : ℝ)
    (hb : ∀ θ : ℝ, b < θ → 0 ≤ θ ∧ q < L.ψ θ)
    (W W' : ℝ → ℝ)
    (hW : AvramDividend.Classical.IsScaleFunction L q W)
    (hW' : AvramDividend.Classical.IsScaleFunction L q W') :
    ∀ y : ℝ, 0 < y → W y = W' y := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) :=
    fun hx hmem => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hmem))
  have hcontW : ContinuousOn W (Ioi (0 : ℝ)) :=
    hW.2.2.1.mono hsub
  have hcontW' : ContinuousOn W' (Ioi (0 : ℝ)) :=
    hW'.2.2.1.mono hsub
  have hlap : ∀ θ : ℝ, b < θ →
      IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * W x) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * W' x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * W x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * W' x := by
    intro θ hθ
    have hθ' := hb θ hθ
    have h1 := hW.2.2.2.2 θ hθ'.1 hθ'.2
    have h2 := hW'.2.2.2.2 θ hθ'.1 hθ'.2
    have h1i : IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * W x) (Ioi (0 : ℝ)) := by
      simpa only [neg_mul] using h1.1
    have h2i : IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * W' x) (Ioi (0 : ℝ)) := by
      simpa only [neg_mul] using h2.1
    have h1e : (∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * W x) = (L.ψ θ - q)⁻¹ := by
      simpa only [neg_mul] using h1.2
    have h2e : (∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * W' x) = (L.ψ θ - q)⁻¹ := by
      simpa only [neg_mul] using h2.2
    exact ⟨h1i, h2i, by rw [h1e, h2e]⟩
  exact AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq_signed
    W W' b hcontW hcontW' hlap
