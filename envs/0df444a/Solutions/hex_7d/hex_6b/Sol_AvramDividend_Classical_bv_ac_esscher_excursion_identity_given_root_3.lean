-- Prove2me | solution 3 for AvramDividend.Classical.bv_ac_esscher_excursion_identity_given_root
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T06:10:55.119591+00:00
-- url     : https://prove2.me/submissions/7de4c8b4-0ece-47c8-8353-bdc889b8af79
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_e5.hex_6a.Thm_AvramDividend_Classical_bv_ac_esscher_excursion_measure_given_root
import Theorems.hex_43.hex_2e.Thm_AvramDividend_Classical_continuousOn_measureReal_Ici_of_finite_pos_noAtoms

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hbv : X.BoundedVariation) (hac : X.ν ≪ volume)
    (φ : ℝ) (hφ : 0 < φ) (hroot : X.ψ φ = q) :
    ∃ (V : ℝ → ℝ) (μ : Measure ℝ),
      NullSingletonClass μ ∧
      (∀ x : ℝ, 0 < x → μ (Ici x) ≠ ⊤) ∧
      ContinuousOn (fun t : ℝ => μ.real (Ici t)) (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → W x = Real.exp (φ * x) * V x) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b →
        V b = V a * Real.exp (∫ t in a..b, μ.real (Ici t))) := by
  obtain ⟨V, μ, hNull, hfin, hWexp, hVrep⟩ :=
    AvramDividend.Classical.bv_ac_esscher_excursion_measure_given_root X hX q hq W hW hbv hac φ hφ hroot
  haveI := hNull
  have hCont : ContinuousOn (fun t : ℝ => μ.real (Ici t)) (Ioi 0) :=
    AvramDividend.Classical.continuousOn_measureReal_Ici_of_finite_pos_noAtoms μ hfin
  exact ⟨V, μ, hNull, hfin, hCont, hWexp, hVrep⟩
