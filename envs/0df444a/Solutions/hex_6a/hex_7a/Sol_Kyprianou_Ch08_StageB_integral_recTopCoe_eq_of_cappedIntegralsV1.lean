-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.integral_recTopCoe_eq_of_cappedIntegralsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:24:45.527803+00:00
-- url     : https://prove2.me/submissions/36543d97-2585-4091-9e53-aa7eb7a1baf6

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → WithTop ℝ≥0) (f g : ℝ≥0 → Ω → ℝ)
    (hf : ∀ t w, ‖f t w‖ ≤ 1) (hg : ∀ t w, ‖g t w‖ ≤ 1)
    (h : ∀ n : ℕ,
      let E := {w | τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
      let r := fun w => (min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA
      AEStronglyMeasurable (E.indicator (fun w => f (r w) w)) P ∧
      AEStronglyMeasurable (E.indicator (fun w => g (r w) w)) P ∧
      (∫ w, E.indicator (fun w => f (r w) w) w ∂P) =
        ∫ w, E.indicator (fun w => g (r w) w) w ∂P) :
    (∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => f t w) (τ w) ∂P) =
      ∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => g t w) (τ w) ∂P := by
  classical
  let R := fun (n : ℕ) w => (min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA
  let E := fun n : ℕ => {w | τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  let F := fun (k : ℝ≥0 → Ω → ℝ) (n : ℕ) => (E n).indicator (fun w => k (R n w) w)
  let L := fun (k : ℝ≥0 → Ω → ℝ) w => WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => k t w) (τ w)
  have hLim (k : ℝ≥0 → Ω → ℝ) (hk : ∀ t w, ‖k t w‖ ≤ 1)
      (hm : ∀ n, AEStronglyMeasurable (F k n) P) :
      Tendsto (fun n => ∫ w, F k n w ∂P) atTop (𝓝 (∫ w, L k w ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hm (integrable_const 1)
    · intro n
      apply Eventually.of_forall
      intro w
      by_cases hw : w ∈ E n
      · rw [show F k n w = k (R n w) w from indicator_of_mem hw _]
        exact hk _ _
      · simp [F, hw]
    · apply Eventually.of_forall
      intro w
      apply tendsto_const_nhds.congr'
      cases hw : τ w with
      | top => exact Eventually.of_forall (fun n => by simp [L,F,E,hw])
      | coe t =>
        obtain ⟨n,hn⟩ := exists_nat_ge t
        filter_upwards [eventually_ge_atTop n] with m hm
        have htm : t ≤ (m : ℝ≥0) := hn.trans (Nat.cast_le.mpr hm)
        have ht' : (t : WithTop ℝ≥0) ≤ ((m : ℝ≥0) : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.mpr htm
        have he : w ∈ E m := by simpa [E,hw] using ht'
        have hmin : min (τ w) ((m : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by
          rw [hw, min_eq_left ht']
        rw [show F k m w = k (R m w) w from indicator_of_mem he _]
        have hR : R m w = t := by
          dsimp only [R]
          rw [hmin]
          rfl
        rw [hR]
        dsimp only [L]
        rw [hw]
        rfl
  have h1 := hLim f hf (fun n => (h n).1)
  have h2 := hLim g hg (fun n => (h n).2.1)
  exact tendsto_nhds_unique (h1.congr (fun n => (h n).2.2)) h2
