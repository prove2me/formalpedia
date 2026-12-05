-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.deterministicReserveFuturePathProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:14:26.866404+00:00
-- url     : https://prove2.me/submissions/f182bbbf-9dcc-4266-91f1-43a10afebc98

import Theorems.hex_01.hex_ad.Thm_Kyprianou_Ch08_StageB_fixedReserveAndFutureIncrementPathProduct
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (t : ℝ≥0) (y : ℝ) :
    let H := fun w => y + A.X t w
    let Y := fun w s => A.X (t+s) w - A.X t w
    let Z := fun w s => A.X s w
    Measure.map (fun w => (H w, Y w)) P = (P.map H).prod (P.map Z) := by
  intro H Y Z
  let shift := fun x : ℝ => y+x
  let G := fun w : Ω => (A.X t w, Y w)
  let K := Prod.map shift (id : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ))
  have hm (s : ℝ≥0) : Measurable (A.X s) := (A.adapted s).mono (F.le s) le_rfl
  have hY : Measurable Y := measurable_pi_lambda _ fun s => (hm _).sub (hm _)
  have hZ : Measurable Z := measurable_pi_lambda _ hm
  have hmG : Measurable G := (hm t).prodMk hY
  have hS : Measurable shift := measurable_const.add measurable_id
  have hK : Measurable K := hS.prodMap measurable_id
  have hPr : P.map G = (P.map (A.X t)).prod (P.map Z) :=
    fixedReserveAndFutureIncrementPathProduct A t
  letI : IsProbabilityMeasure (P.map (A.X t)) := Measure.isProbabilityMeasure_map (hm t).aemeasurable
  letI : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  change P.map (K ∘ G) = _
  rw [← Measure.map_map hK hmG, hPr,
    ← Measure.map_prod_map _ _ hS measurable_id,
    Measure.map_map hS (hm t), Measure.map_id] <;> rfl
