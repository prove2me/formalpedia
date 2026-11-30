-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_rightCont_levy_same_paths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:24:26.688931+00:00
-- url     : https://prove2.me/submissions/42ce6628-8983-4512-b36f-36342de39fb4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Copy the original paths and triplet into the right-continuous filtration, using the proved independence of future increments from that filtration. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    ∃ Y : SpectrallyNegativeLevy P 𝓕.rightCont,
      Y.X = X.X ∧ Y.c = X.c ∧ Y.σ = X.σ ∧ Y.ν = X.ν ∧ Y.Standing := by
  let Y : SpectrallyNegativeLevy P 𝓕.rightCont :=
    { X := X.X
      c := X.c
      σ := X.σ
      ν := X.ν
      isProbability := X.isProbability
      σ_nonneg := X.σ_nonneg
      ν_Ici := X.ν_Ici
      ν_integrable := X.ν_integrable
      X_zero := X.X_zero
      rightCont := X.rightCont
      leftLim := X.leftLim
      noPosJumps := X.noPosJumps
      adapted := fun t => (X.adapted t).mono (𝓕.le_rightCont t) le_rfl
      indepIncrements := levy_indepIncrements_rightCont X
      stationaryIncrements := X.stationaryIncrements
      laplace := X.laplace }
  exact ⟨Y,rfl,rfl,rfl,rfl,hX⟩
