-- Prove2me | solution 2 for Noba2021.Bridges.barrierGapAcrossLeg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:53:19.290007+00:00
-- url     : https://prove2.me/submissions/87837c10-99f5-4fdc-9363-f1c483a5048f

import Theorems.hex_17.hex_97.Thm_Noba2021_Bridges_clippedGapSaturation
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem solution (ε g m : ℝ) (hg : g ∈ Icc 0 ε) :
    let l := max 0 m - max 0 (m-(ε-g))
    let r := max 0 m - max 0 (m-g)
    g+l ∈ Icc g ε ∧ g-r ∈ Icc 0 g ∧
    (ε ≤ m → g+l = ε ∧ g-r = 0) := by
  dsimp only
  have H := Noba2021.Bridges.clippedGapSaturation m (ε-g) (sub_nonneg.mpr hg.2)
  have G := Noba2021.Bridges.clippedGapSaturation m g hg.1
  dsimp only at H G
  refine ⟨⟨by linarith [H.1.1],by linarith [H.1.2]⟩,
    ⟨by linarith [G.1.2],by linarith [G.1.1]⟩,?_⟩
  intro hm
  have hL := H.2.2.1 (show ε-g ≤ m by linarith [hg.1])
  have hR := G.2.2.1 (hg.2.trans hm)
  exact ⟨by linarith,by linarith⟩
