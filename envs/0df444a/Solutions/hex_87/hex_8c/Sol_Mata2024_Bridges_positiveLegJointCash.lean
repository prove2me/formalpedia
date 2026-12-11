-- Prove2me | solution 1 for Mata2024.Bridges.positiveLegJointCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.767131+00:00
-- url     : https://prove2.me/submissions/b7d36795-9783-4c4b-8f74-463f50330f5b

import Theorems.hex_b7.hex_ee.Thm_Mata2024_Bridges_rightContinuousJointEvaluation
import Theorems.hex_8f.hex_02.Thm_Mata2024_Bridges_positiveLegReflectionPath
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_23.hex_ff.Thm_Noba2021_Bridges_cappedFiltrationCoordinate
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (z : Ω → ℝ) (hz : Measurable z) (b : ℝ) (hb : 0 < b) :
    let y (ω : Ω) (s : ℝ) := if s < 0 then 0 else z ω + X s.toNNReal ω
    Measurable (fun p : ℝ≥0×Ω => Lst (y p.2) b (p.1 : ℝ)) ∧
      Measurable (fun p : ℝ≥0×Ω => Rst (y p.2) b (p.1 : ℝ)) := by
  dsimp only
  let y (ω : Ω) (s : ℝ) := if s < 0 then 0 else z ω + X s.toNNReal ω
  let L (t : ℝ≥0) (ω : Ω) := Lst (y ω) b (t : ℝ)
  let R (t : ℝ≥0) (ω : Ω) := Rst (y ω) b (t : ℝ)
  have hy (ω : Ω) : PathHyp (y ω) b :=
    Noba2021.Bridges.initialAtomPathHyp (fun t => X t ω) (hC ω) (z ω) b hb
  have hm (t : ℝ≥0) : Measurable (L t) ∧ Measurable (R t) := by
    have H (s : ℝ) (_ : s ≤ (t : ℝ)) : Measurable (fun ω => y ω s) := by
      by_cases hs : s < 0
      · simpa only [y,if_pos hs] using (measurable_const (a := (0 : ℝ)))
      · simpa only [y,if_neg hs,Pi.add_def] using hz.add (hX s.toNNReal)
    exact Noba2021.Bridges.cappedFiltrationCoordinate y b (t : ℝ) t.coe_nonneg hy H
  have hcL (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => L s ω) (Ici t) t :=
    (Mata2024.Bridges.positiveLegReflectionPath (fun s => X s ω) (hC ω) b (z ω) hb).2.2.2.2.1 t
  have hcR (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => R s ω) (Ici t) t :=
    (Mata2024.Bridges.positiveLegReflectionPath (fun s => X s ω) (hC ω) b (z ω) hb).2.2.2.2.2.1 t
  exact ⟨Mata2024.Bridges.rightContinuousJointEvaluation L (fun t => (hm t).1) hcL,
    Mata2024.Bridges.rightContinuousJointEvaluation R (fun t => (hm t).2) hcR⟩
