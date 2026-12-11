-- Prove2me | solution 1 for Mata2024.Bridges.linearRationalLevyEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:11:28.041353+00:00
-- url     : https://prove2.me/submissions/02252e49-130b-4096-8f09-ceb282cf031c

import Theorems.hex_bc.hex_69.Thm_Mata2024_Bridges_unitRationalShiftLaw
import Theorems.hex_f8.hex_61.Thm_Kyprianou_Ch07_finiteMeanMaximalUnitOscillationsIntegrable
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ T : ℝ≥0,
      (∫⁻ ω, ∑ j ∈ Finset.range (⌊(T : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|M.X ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ))) ω-M.X j ω|) ∂P)
        ≤ C*(1+(T : ℝ≥0∞)) := by
  let U (j : ℕ) (ω : Ω) := ⨆ r : ℚ, ENNReal.ofReal
    (|M.X ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ))) ω-M.X j ω|)
  let V (ω : Ω) := ⨆ r : ℚ, ENNReal.ofReal (|M.X (min 1 (Real.toNNReal (r : ℝ))) ω|)
  let C := ∫⁻ ω, V ω ∂P
  let A := Kyprianou.Ch07.maximalUnitIncrement M.X 0
  have hX := Noba2021.Bridges.realLevyLawAdapter M
  have hA := Kyprianou.Ch07.finiteMeanMaximalUnitOscillationsIntegrable P M.X hX hM.abs 0
  have hpath := Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P M.X hX
  have hnon : 0 ≤ᵐ[P] A := by
    filter_upwards [hpath] with ω hw
    simpa [A] using hw 0 0 (by simp) (by simp)
  have hc : C < ⊤ := by
    apply lt_of_le_of_lt (b := ∫⁻ ω, ENNReal.ofReal (A ω) ∂P) _
      ((hasFiniteIntegral_iff_ofReal hnon).mp hA.2)
    apply lintegral_mono_ae
    filter_upwards [hpath] with ω hw
    apply iSup_le
    intro r
    have H := hw 0 (min 1 (Real.toNNReal (r : ℝ))) (by simp) (by simp)
    exact ENNReal.ofReal_le_ofReal (by simpa [A,M.levy.start_zero] using H)
  refine ⟨C,hc,fun T => ?_⟩
  let n := ⌊(T : ℝ)⌋₊
  change (∫⁻ ω, ∑ j ∈ Finset.range (n+1), U j ω ∂P) ≤ _
  have hmX (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le _) le_rfl
  have hmU (j : ℕ) : Measurable (U j) :=
    Measurable.iSup fun r => ENNReal.measurable_ofReal.comp ((hmX _).sub (hmX _)).abs
  have H (j : ℕ) : (∫⁻ ω, U j ω ∂P) = C :=
    Mata2024.Bridges.unitRationalShiftLaw M j
  rw [lintegral_finsetSum _ (fun j _ => hmU j)]
  simp_rw [H]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hn : (n : ℝ≥0∞) ≤ (T : ℝ≥0∞) := by
    have HH : (n : ℝ≥0) ≤ T := by
      exact_mod_cast Nat.floor_le T.coe_nonneg
    exact_mod_cast HH
  rw [Nat.cast_add,Nat.cast_one,mul_comm,add_comm]
  exact mul_le_mul' le_rfl (add_le_add_right hn 1)
