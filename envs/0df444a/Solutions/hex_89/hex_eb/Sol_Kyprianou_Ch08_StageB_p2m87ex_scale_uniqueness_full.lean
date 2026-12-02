-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness_full
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T11:43:27.927488+00:00
-- url     : https://prove2.me/submissions/aae0d018-7bb4-4217-b588-11eb1a677428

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
    ∀ y : ℝ, W y = W' y := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) :=
    fun hx hmem => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hmem))
  have hpos : ∀ y : ℝ, 0 < y → W y = W' y := by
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
  intro y
  by_cases hy : y < 0
  · rw [hW.1 y hy, hW'.1 y hy]
  by_cases hy0 : 0 < y
  · exact hpos y hy0
  · have hyz : y = 0 := le_antisymm (le_of_not_gt hy0) (le_of_not_gt hy)
    subst hyz
    have hcW : ContinuousWithinAt W (Ici (0 : ℝ)) 0 :=
      hW.2.2.1.continuousWithinAt (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    have hcW' : ContinuousWithinAt W' (Ici (0 : ℝ)) 0 :=
      hW'.2.2.1.continuousWithinAt (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    have h1 : Tendsto W (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds (W 0)) :=
      Filter.Tendsto.mono_left hcW.tendsto (nhdsWithin_mono 0 hsub)
    have h2 : Tendsto W' (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds (W' 0)) :=
      Filter.Tendsto.mono_left hcW'.tendsto (nhdsWithin_mono 0 hsub)
    have hev : ∀ᶠ x in nhdsWithin 0 (Ioi (0 : ℝ)), W x = W' x := by
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with x hx
      exact hpos x hx
    exact tendsto_nhds_unique_of_eventuallyEq h1 h2 hev
