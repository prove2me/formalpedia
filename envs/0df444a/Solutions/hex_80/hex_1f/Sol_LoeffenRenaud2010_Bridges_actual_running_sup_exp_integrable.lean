-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_running_sup_exp_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:46:49.715843+00:00
-- url     : https://prove2.me/submissions/73c8abf1-3d85-41cb-9f99-33f24fdec949

import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_88.hex_7d.Thm_Kyprianou_Ch04_kw47_universal_exp_runningSup_integrable
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (T : ℝ≥0) :
    Integrable (fun w : Ω => Real.exp (θ*runningSup X T w)) P := by
  obtain ⟨Z,mZ,κ,hκ,F,Y,hY,_,_,_⟩ :=
    LoeffenRenaud2010.Bridges.canonical_real_path_law X
  letI : MeasurableSpace Z := mZ
  have H := Kyprianou.Ch04.kw47_universal_exp_runningSup_integrable Y θ hθ T
  have H' := (integrable_map_measure H.aestronglyMeasurable hκ.aemeasurable).mp H
  refine H'.congr (ae_of_all _ (fun w => ?_))
  dsimp only [Function.comp_apply]
  have hs : runningSup Y T (κ w) = runningSup X T w := by
    unfold runningSup
    simp_rw [hY]
  rw [hs]
