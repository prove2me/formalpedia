-- Prove2me | solution 1 for Mata2024.Bridges.originalNegativeBandZeroCount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:11:23.316515+00:00
-- url     : https://prove2.me/submissions/bd88aa19-2b6b-4f18-8971-d28360484f48

import Theorems.hex_07.hex_0f.Thm_originalLevyCountProfileOnBoundedWindowV1
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Theorems.hex_57.hex_d5.Thm_Mata2024_Bridges_levyNegativeFiniteBand
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024 Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (t : ℝ≥0) (a : ℝ) (ha : a < 0) :
    let B := Ioc (0:ℝ) (t:ℝ) ×ˢ Iic a
    P {ω | pathJumpMeasure M.X (fun u v => leftLim (fun s => M.X s v) u) ω B = 0} =
      ENNReal.ofReal (Real.exp (-((t:ℝ)*(M.ν (Iic a)).toReal))) := by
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
  have hm0 : MeasurableSet {v : Unit→ℝ≥0∞ | v () = 0} :=
    measurableSet_eq_fun (measurable_pi_apply ()) measurable_const
  have e := congrArg (fun μ : Measure (Unit→ℝ≥0∞) => μ {v | v () = 0}) hP
  rw [Measure.map_apply_of_aemeasurable hmX hm0,Measure.map_apply hmY hm0] at e
  change P {ω | count ω=0} = Q {ω | W.N ω B=0} at e
  change P {ω | count ω=0} = _
  rw [e]
  have hI : LevyStochCalc.Poisson.referenceIntensity M.ν B = (t:ℝ≥0∞)*M.ν (Iic a) := by
    unfold LevyStochCalc.Poisson.referenceIntensity B
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (fun x hx => hx.1.le),Real.volume_Ioc,sub_zero,ENNReal.ofReal_coe_nnreal]
  have hFin := (Mata2024.Bridges.levyNegativeFiniteBand M a ha).ne
  have hz : LevyStochCalc.Poisson.referenceIntensity M.ν B ≠ ⊤ := by
    rw [hI]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hFin
  change Q ((fun ω => W.N ω B) ⁻¹' ({0}:Set ℝ≥0∞)) = _
  rw [← Measure.map_apply (W.measurable_eval hmB) (measurableSet_singleton (0:ℝ≥0∞)),
    W.poisson_law hmB hz,LevyStochCalc.Poisson.poissonMeasureENN,
    Measure.map_apply (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))) (measurableSet_singleton _)]
  rw [show (fun n : ℕ => (n:ℝ≥0∞)) ⁻¹' ({0}:Set ℝ≥0∞) = {0} by ext n; simp,
    poissonMeasure_singleton]
  simp [hI,ENNReal.toReal]
