-- Prove2me | solution 1 for Noba2021.Bridges.stoppedResidualMomentSmall
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:39:03.628482+00:00
-- url     : https://prove2.me/submissions/4bdcf423-2cec-4a9a-a3ca-394bca2e8c35

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_ff.Thm_Noba2021_Bridges_stoppedRemainingIncrementLaw
import Theorems.hex_63.hex_dc.Thm_Noba2021_Bridges_stoppedExitSmallTimeProbability
import Theorems.hex_4a.hex_09.Thm_Noba2021_Bridges_levySmallTimeTailAndAbsolute
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (r : ℝ) (hr : 0 < r)
    (hContact : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → r≤|M.X s ω|) :
    ∃ B C : ℝ≥0∞, B < ⊤ ∧ C < ⊤ ∧
      ∀ t : ℝ≥0, 0<t → t≤1 →
        (∫⁻ ω in {ω | τ ω < (t:WithTop ℝ≥0)},
          ENNReal.ofReal |M.X t ω-M.X ((τ ω).untopD 0) ω| ∂P) ≤
          (t:ℝ≥0∞)*B*ENNReal.ofReal
            (Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C.toReal*(t:ℝ)) := by
  obtain ⟨C,hC,hTail,hAbs⟩ := Noba2021.Bridges.levySmallTimeTailAndAbsolute M hM
  let c := ENNReal.ofReal (min ((r/2)^2) (r/2))
  let B := 2*(C/c)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_min (by positivity) (by positivity))).ne'
  have hb : B < ⊤ := ENNReal.mul_lt_top (by norm_num) (ENNReal.div_lt_top hC.ne hc)
  refine ⟨B,C,hb,hC,fun t ht ht₁ => ?_⟩
  let A := {ω | τ ω<(t:WithTop ℝ≥0)}
  let E := ENNReal.ofReal (Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C.toReal*(t:ℝ))
  have hm := Noba2021.Bridges.stoppedRemainingIncrementLaw M τ hτ t (fun z => ENNReal.ofReal |z|)
    measurable_abs.ennreal_ofReal
  dsimp only at hm
  rw [hm]
  change (∫⁻ ω in A, ∫⁻ u, ENNReal.ofReal |M.X (t-(τ ω).untopD 0) u| ∂P ∂P) ≤ (t:ℝ≥0∞)*B*E
  have H (ω : Ω) : (∫⁻ u, ENNReal.ofReal |M.X (t-(τ ω).untopD 0) u| ∂P)≤E :=
    hAbs t ht ht₁ _ tsub_le_self
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  have hA := Noba2021.Bridges.stoppedExitSmallTimeProbability M τ hτ t r (C/c) hContact
    (fun u hu => (hTail (r/2) (by positivity) u (hu.trans ht₁)).trans (by gcongr))
  have hB' : P A ≤ (t:ℝ≥0∞)*B := hA.trans_eq (by unfold B; ac_rfl)
  calc
    E*P A ≤ E*((t:ℝ≥0∞)*B) := by gcongr
    _ = _ := mul_comm _ _
