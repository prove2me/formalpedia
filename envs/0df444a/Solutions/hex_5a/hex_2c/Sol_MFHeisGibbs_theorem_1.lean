-- Prove2me | solution 1 for MFHeisGibbs.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T07:30:55.034098+00:00
-- url     : https://prove2.me/submissions/8a94005d-3868-4ef1-850c-61df5211c732

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
import Theorems.hex_83.hex_8a.Thm_MFHeisGibbs_finite_temperature_coherent_gap_order
import Theorems.hex_d4.hex_87.Thm_MFHeisGibbs_finite_temperature_davies_gap_order
import Theorems.hex_d4.hex_44.Thm_MFHeisGibbs_finite_temperature_gaussian_gap_order
import Theorems.hex_01.hex_c9.Thm_MFHeisGibbs_zero_temperature_gap_order

open Filter Topology MFHeisGibbs

theorem solution :
    (∀ f : ℝ → ℂ, IsKMSFilter f → ∀ s : ℝ, 0 < s → ∀ β : ℝ, 0 ≤ β →
      GapOrder (LC β f) (phase β) ∧ GapOrder (LD β f) (phase β) ∧
        GapOrder (LFall β s f) (phase β)) ∧
    (∀ (f : ℝ → ℂ) (c₀ cm : ℝ), IsKMSFilter f → f 0 = c₀ → Tendsto f atBot (𝓝 (cm : ℂ)) →
      0 < c₀ → c₀ ≤ cm → cm ≤ 1 → ∀ s : ℝ, 0 < s →
      GapOrder (LCinf c₀ cm) 1 ∧ GapOrder (LDinf c₀ cm) 1 ∧
        GapOrder (LFinf cm (bSigma s f)) 1) := by
  refine ⟨?_, zero_temperature_gap_order⟩
  intro f hf s hs β hβ
  exact ⟨finite_temperature_coherent_gap_order f hf β hβ,
    finite_temperature_davies_gap_order f hf β hβ,
    finite_temperature_gaussian_gap_order f hf s hs β hβ⟩
