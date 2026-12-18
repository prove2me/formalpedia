-- Prove2me | solution 1 for PersuasionStopping.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:51:49.677206+00:00
-- url     : https://prove2.me/submissions/7f3292c3-bf30-4670-9209-ec1208de48a9

import Mathlib
import Theorems.hex_03.hex_40.Thm_PersuasionStopping_CentralBank_thresholds_exist
import Theorems.hex_df.hex_c8.Thm_PersuasionStopping_CentralBank_tailCensor_props
import Theorems.hex_09.hex_3a.Thm_PersuasionStopping_CentralBank_tailCensor_multipliers
import Theorems.hex_f1.hex_3d.Thm_PersuasionStopping_theorem_5

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open PersuasionStopping

theorem solution (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hθ : θlow ∈ Ico (0 : ℝ) 1)
    (hdens : CentralBank.IsRegularDensity dens) :
    ∃ Tstar : ℝ, 0 < Tstar ∧
      ∃ θstar ∈ Icc (1 / 2 : ℝ)
          ((1 + ∫ θ in Iio (1 / 2 : ℝ), θ ∂(CentralBank.priorOf dens)) /
            (1 + CentralBank.cdfOf dens (1 / 2))),
        ∃ α β : ℝ → ℝ, CentralBank.IsODE2Solution dens r Tstar (max θlow θstar) α β ∧
          ∀ Tbar : ℝ, Tstar ≤ Tbar →
            (CentralBank.model Tbar r θlow dens).SolvesR1
              (CentralBank.tailCensor dens α β Tstar) := by
  obtain ⟨Tstar, hT, θstar, hθs, α, β, hsol, hcase⟩ :=
    CentralBank.thresholds_exist r θlow dens hr hθ hdens
  refine ⟨Tstar, hT, θstar, hθs, α, β, hsol, fun Tbar hTbar => ?_⟩
  obtain ⟨hStd, hIn, hmps, hslack, -, -, -⟩ :=
    CentralBank.tailCensor_props r θlow dens hr hθ hdens Tstar (max θlow θstar) hT α β hsol Tbar hTbar
  obtain ⟨Λ, ν, Γ, mhat, s, hΛ, hΓ, hΓc, hν, hsel, hfoc, hcs⟩ :=
    CentralBank.tailCensor_multipliers r θlow dens hr hθ hdens Tstar (max θlow θstar) hT α β hsol
      (le_max_left _ _) hcase Tbar hTbar
  refine theorem_5 _ hStd _ Λ ν Γ mhat s hIn hΛ hΓ hΓc hν hsel hfoc ?_ ?_ hcs
  · intro t ht
    rw [hslack t ht.1]
  · intro m _
    rw [hmps m]
