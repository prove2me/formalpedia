-- Prove2me | solution 1 for Mata2024.Bridges.hresCompactReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:41:37.445844+00:00
-- url     : https://prove2.me/submissions/d45004b4-6baa-4fba-a449-f409d6f48490

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q b : ℝ) (f : ℝ→ℝ) :
    Hres M q b f=Hres M q b ((Icc (0:ℝ) b).indicator f) := by
  funext x
  apply integral_congr_ae
  filter_upwards [M.levy.cadlag_ae] with ω ho
  let p (t : ℝ≥0) := M.X t ω
  let Y := upper M b x
  let T := strictBelow Y 0
  have h0 := congrFun M.levy.start_zero ω
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  change (if (t.toNNReal:WithTop ℝ≥0) < T ω then Real.exp (-q*t)*f (Y t.toNNReal ω) else 0)=
    (if (t.toNNReal:WithTop ℝ≥0) < T ω then Real.exp (-q*t)*(Icc (0:ℝ) b).indicator f (Y t.toNNReal ω) else 0)
  by_cases h : (t.toNNReal:WithTop ℝ≥0) < T ω
  · have hY : Y t.toNNReal ω∈Icc 0 b := by
      refine ⟨?_,?_⟩
      · by_contra! hY
        exact h.not_ge (sInf_le ⟨t.toNNReal,hY,rfl⟩)
      · have hs := (Noba2021.Bridges.runningSupForCadlag p ho h0).2.1 t.toNNReal
        dsimp [Y,upper,Kyprianou.Ch03.reflectedSup,p] at hs ⊢
        exact sub_le_self _ (sub_nonneg.mpr (hs.1.trans (le_max_right ..)))
    simp only [if_pos h,indicator_of_mem hY]
  · simp only [if_neg h]
