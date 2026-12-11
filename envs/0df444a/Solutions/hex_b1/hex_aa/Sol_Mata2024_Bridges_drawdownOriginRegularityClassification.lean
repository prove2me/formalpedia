-- Prove2me | solution 1 for Mata2024.Bridges.drawdownOriginRegularityClassification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:16:07.838558+00:00
-- url     : https://prove2.me/submissions/19b7f3fe-66db-4855-8e56-011b7c62d747

import Theorems.hex_a6.hex_80.Thm_Mata2024_Bridges_infiniteNegativeActivityEarlyJumps
import Theorems.hex_67.hex_8b.Thm_Mata2024_Bridges_earlyDownwardJumpsDrawdown
import Theorems.hex_94.hex_fd.Thm_Mata2024_Bridges_downRegularDrawdownOrigin
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Theorems.hex_c7.hex_5b.Thm_Noba2021_Bridges_bvNegativeDriftImmediateLowerPassage
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M)
    (h : ¬ (BV M ∧ 0 ≤ adjustedDrift M ∧ M.ν (Iio (0:ℝ)) < ⊤)) :
    ∀ᵐ ω ∂P, strictBelow (upper M 0 0) 0 ω = 0 := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  by_cases hb : BV M
  · by_cases hd : 0 ≤ adjustedDrift M
    · have hInf : M.ν (Iio (0:ℝ)) = ⊤ :=
        top_unique (le_of_not_gt (fun hf => h ⟨hb,hd,hf⟩))
      exact Mata2024.Bridges.earlyDownwardJumpsDrawdown M
        (Mata2024.Bridges.infiniteNegativeActivityEarlyJumps M hInf)
    · have hBigL := Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F N hM.1
      have hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} N.ν := by
        refine ⟨continuous_abs.measurable.aestronglyMeasurable,?_⟩
        rw [hasFiniteIntegral_def]
        simpa [Real.enorm_eq_ofReal_abs,abs_abs] using hBigL
      exact Mata2024.Bridges.downRegularDrawdownOrigin M
        (Noba2021.Bridges.bvNegativeDriftImmediateLowerPassage N hb hBig (lt_of_not_ge hd))
  · exact Mata2024.Bridges.downRegularDrawdownOrigin M
      ((Noba2021.Bridges.ubvStrictPassageZero N hb).mono (fun ω hw => hw.2))
