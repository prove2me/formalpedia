-- Prove2me | solution 1 for Mata2024.Bridges.originalNegativeBandCountMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:49:00.897275+00:00
-- url     : https://prove2.me/submissions/01227722-f5db-4567-9d84-c0d8cc279962

import Theorems.hex_07.hex_0f.Thm_originalLevyCountProfileOnBoundedWindowV1
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024 Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (t : ℝ≥0) (a : ℝ) (ha : a < 0) :
    let B := Ioc (0:ℝ) (t:ℝ) ×ˢ Iic a
    AEMeasurable (fun ω => pathJumpMeasure M.X (fun u v => leftLim (fun s => M.X s v) u) ω B) P := by
  dsimp only
  let B := Ioc (0:ℝ) (t:ℝ) ×ˢ Iic a
  let count (ω : Ω) := pathJumpMeasure M.X (fun u v => leftLim (fun s => M.X s v) u) ω B
  let N₀ : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  letI : SigmaFinite M.ν := Noba2021.Bridges.levyMeasureSigmaFinite M.ν ⟨M.triplet.1,M.triplet.2.1⟩
  obtain ⟨Ω',m,Q,hQ,W,hW⟩ :=
    originalLevyCountProfileOnBoundedWindowV1 (I:=Unit) P M.X M.γ M.σ2 M.ν
      (Noba2021.Bridges.realLevyLawAdapter N₀) M.triplet t
  letI : MeasurableSpace Ω' := m
  letI : IsProbabilityMeasure Q := hQ
  have hband : ∃ c : ℝ, 0<c ∧ Iic a ⊆ {z : ℝ | c < |z|} := by
    refine ⟨-a/2,by linarith,?_⟩
    intro z hz
    have H : z ≤ a := hz
    simp [abs_of_nonpos (H.trans ha.le)]
    linarith
  have hmB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Iic
  have hLaw := hW (Iic a) measurableSet_Iic hband (fun _ : Unit => B) (fun _ => hmB) (fun _ => Subset.rfl)
  let Y (ω : Ω') (_ : Unit) := W.N ω B
  have hmY : Measurable Y := measurable_pi_lambda _ (fun _ => W.measurable_eval hmB)
  have hP : P.map (fun ω (_ : Unit) => count ω) = Q.map Y := hLaw
  letI : IsProbabilityMeasure (Q.map Y) := Measure.isProbabilityMeasure_map hmY.aemeasurable
  have hmX : AEMeasurable (fun ω (_ : Unit) => count ω) P :=
    AEMeasurable.of_map_ne_zero (by
      rw [hP]
      intro h
      have H : (Q.map Y) univ = 1 := measure_univ
      simp [h] at H)
  exact (measurable_pi_apply ()).comp_aemeasurable hmX
