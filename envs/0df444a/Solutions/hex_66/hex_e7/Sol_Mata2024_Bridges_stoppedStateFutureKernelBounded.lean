-- Prove2me | solution 1 for Mata2024.Bridges.stoppedStateFutureKernelBounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:10:24.577176+00:00
-- url     : https://prove2.me/submissions/1d0dea48-2ccf-4312-851d-f3f8a1fc29c1

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_c5.hex_31.Thm_Noba2021_Bridges_stoppedStateFutureDiscountedKernelReal
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (τ : Ω→WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω→ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (G : ℝ × (ℝ≥0→ℝ)→ℝ) (hG : Measurable G) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ p, ‖G p‖ ≤ C) (q : ℝ) (hq : 0<q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
    (∫ ω,Noba2021.disc q (τ ω)*G (U ω,V ω) ∂P) =
      ∫ ω,Noba2021.disc q (τ ω)*(∫ u,G (U ω,fun t => M.X t u) ∂P) ∂P := by
  dsimp only
  let c := C+1
  have hc : 0 < c := by unfold c; linarith
  let G' (p : ℝ×(ℝ≥0→ℝ)) := G p/c
  have hG' : Measurable G' := hG.div_const c
  have hB' (p : ℝ×(ℝ≥0→ℝ)) : |G' p| ≤ 1 := by
    rw [show G' p = G p/c from rfl,abs_div,abs_of_pos hc,div_le_one hc]
    exact (by simpa only [Real.norm_eq_abs] using hB p : |G p|≤C).trans (by unfold c; linarith)
  have H := Noba2021.Bridges.stoppedStateFutureDiscountedKernelReal M τ τ hτ hτ U hU G' hG' hB' q hq
  dsimp only [G'] at H
  simp only [le_rfl,if_true] at H
  simp only [← mul_div_assoc,integral_div] at H
  exact (div_left_inj' hc.ne').mp H
