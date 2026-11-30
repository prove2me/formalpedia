-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_round_expectation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:28:54.985203+00:00
-- url     : https://prove2.me/submissions/475db3d7-5752-4823-b347-4d4de75f4a37

import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

open MinimaxAltRegret.Main in
theorem solution (φ δ : ℝ) (hδ : 0 < δ) (x : Point 2) (hx : x ∈ unitDisk) :
    (δ / (1 + δ)) / 2 ≤
      (δ / (1 + δ)) * diskH2 φ δ x + (1 - δ / (1 + δ)) * diskH1 φ x := by
  unfold diskH2 diskH1
  set a := inner ℝ (diskDir φ) x
  have hp : 0 ≤ δ / (1 + δ) := by positivity
  have hm : 1 - (1 - a) / δ ≤ max (1 - (1 - a) / δ) 0 := le_max_left _ _
  have h1 : δ / (1 + δ) * (1 / 2 * (1 - (1 - a) / δ)) ≤
      δ / (1 + δ) * (1 / 2 * max (1 - (1 - a) / δ) 0) := by gcongr
  have h2 : δ / (1 + δ) * (1 / 2 * (1 - (1 - a) / δ)) + (1 - δ / (1 + δ)) * ((1 - a) / 2) =
      δ / (1 + δ) / 2 := by
    field_simp; ring
  linarith
