-- Prove2me | solution 1 for Noba2021.Bridges.stoppedCoordinateDominatedBySup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:35:34.014563+00:00
-- url     : https://prove2.me/submissions/e12429eb-b345-45ba-a7e4-1a34ab832e30

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0b.hex_38.Thm_Noba2021_finite_extrema
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (T : ℝ≥0) :
    let S (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T
    Integrable S P ∧ ∀ᵐ ω ∂P, ∀ t≤T, |M.X t ω|≤S ω := by
  dsimp only
  refine ⟨Noba2021.finite_extrema P F M hM T,?_⟩
  filter_upwards [M.levy.cadlag_ae] with ω ho
  obtain ⟨C,hC,h⟩ := Noba2021.Bridges.cadlagCompactBound (fun t => M.X t ω) ho T
  have hb : BddAbove ((fun s : ℝ≥0 => |M.X s ω|) '' Icc 0 T) :=
    ⟨C,by
      rintro x ⟨s,hs,he⟩
      change x ≤ C
      rw [← he]
      exact h s hs.2⟩
  intro t ht
  change |M.X t ω| ≤ sSup ((fun s : ℝ≥0 => |M.X s ω|) '' Icc 0 T)
  exact le_csSup hb ⟨t,⟨by positivity,ht⟩,rfl⟩
