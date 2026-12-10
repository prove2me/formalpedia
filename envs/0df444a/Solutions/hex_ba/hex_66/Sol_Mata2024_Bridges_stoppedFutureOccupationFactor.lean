-- Prove2me | solution 1 for Mata2024.Bridges.stoppedFutureOccupationFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:44:40.540688+00:00
-- url     : https://prove2.me/submissions/d6eba39f-e3f5-4852-8f85-e06b5c5a8898

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_07.hex_31.Thm_Noba2021_Bridges_stoppedFutureDiscountFactor
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (G : (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G)
    (q : ℝ) (hq : 0 < q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    (∫ ω, disc q (τ ω)*G (fun u => M.X (s ω+u) ω-M.X (s ω) ω) ∂P) =
      (∫ ω, disc q (τ ω) ∂P)*(∫ ω, G (fun u => M.X u ω) ∂P) := by
  dsimp only
  let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
  let S : Set Ω := {ω | τ ω ≠ ⊤}
  let H (ω : Ω) := disc q (τ ω)
  let Y (ω : Ω) (u : ℝ≥0) := M.X (s ω+u) ω-M.X (s ω) ω
  have Hm : Measurable[hτ.measurableSpace] H :=
    (Noba2021.Bridges.discountContinuous q hq).measurable.comp hτ.measurable
  have J := Noba2021.Bridges.stoppedFutureDiscountFactor M τ hτ H Hm G hG
  have hzero (ω : Ω) (hω : ω ∉ S) : H ω = 0 := by
    have hh : τ ω = ⊤ := by by_contra ht; exact hω ht
    simp [H,hh,disc]
  have hR : (∫ ω in S, H ω ∂P) = ∫ ω, H ω ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  have hL : (∫ ω in S, H ω*G (Y ω) ∂P) = ∫ ω, H ω*G (Y ω) ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω h => by rw [hzero ω h,zero_mul])
  change (∫ ω in S, H ω*G (Y ω) ∂P) = (∫ ω in S, H ω ∂P)*(∫ ω, G (fun u => M.X u ω) ∂P) at J
  rw [hL,hR] at J
  exact J
