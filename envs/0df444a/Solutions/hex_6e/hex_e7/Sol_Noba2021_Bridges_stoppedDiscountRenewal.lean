-- Prove2me | solution 1 for Noba2021.Bridges.stoppedDiscountRenewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:09:08.928633+00:00
-- url     : https://prove2.me/submissions/369c8b38-1f99-4f3d-8e08-3d5c7afba7d0

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_07.hex_31.Thm_Noba2021_Bridges_stoppedFutureDiscountFactor
import Theorems.hex_0e.hex_65.Thm_Noba2021_Bridges_discountAtSumOfTimes
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (K : (ℝ≥0 → ℝ) → WithTop ℝ≥0) (hK : Measurable K)
    (q : ℝ) (hq : 0 < q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let T (ω : Ω) := if τ ω = ⊤ then ⊤ else τ ω+K (fun u => M.X (s ω+u) ω-M.X (s ω) ω)
    (∫ ω, disc q (T ω) ∂P) =
      (∫ ω, disc q (τ ω) ∂P)*(∫ ω, disc q (K (fun u => M.X u ω)) ∂P) := by
  dsimp only
  let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
  let S : Set Ω := {ω | τ ω ≠ ⊤}
  let H (ω : Ω) := disc q (τ ω)
  let Y (ω : Ω) (u : ℝ≥0) := M.X (s ω+u) ω-M.X (s ω) ω
  let G (p : ℝ≥0 → ℝ) := disc q (K p)
  let T (ω : Ω) := if τ ω = ⊤ then ⊤ else τ ω+K (Y ω)
  have hc := (Noba2021.Bridges.discountContinuous q hq).measurable
  have Hm : Measurable[hτ.measurableSpace] H := hc.comp hτ.measurable
  have Gm : Measurable G := hc.comp hK
  have J := Noba2021.Bridges.stoppedFutureDiscountFactor M τ hτ H Hm G Gm
  have he (ω : Ω) : disc q (T ω) = H ω*G (Y ω) := by
    rcases eq_or_ne (τ ω) ⊤ with ht|ht
    · simp [T,H,ht,disc]
    · have hτ' : τ ω = ((s ω):WithTop ℝ≥0) := by
        cases hh : τ ω with
        | top => exact (ht hh).elim
        | coe r => simp only [s,hh,WithTop.untopD_coe]
      change disc q (if τ ω = ⊤ then ⊤ else τ ω+K (Y ω)) = disc q (τ ω)*disc q (K (Y ω))
      rw [if_neg ht,hτ']
      exact Noba2021.Bridges.discountAtSumOfTimes q (s ω) (K (Y ω))
  have hzero (ω : Ω) (hω : ω ∉ S) : H ω = 0 := by
    have hh : τ ω = ⊤ := by by_contra ht; exact hω ht
    simp [H,hh,disc]
  have hR : (∫ ω in S, H ω ∂P) = ∫ ω, H ω ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  have hL : (∫ ω in S, H ω*G (Y ω) ∂P) = ∫ ω, H ω*G (Y ω) ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω h => by rw [hzero ω h,zero_mul])
  change (∫ ω in S, H ω*G (Y ω) ∂P) = (∫ ω in S, H ω ∂P)*(∫ ω, G (fun u => M.X u ω) ∂P) at J
  rw [hL,hR] at J
  change (∫ ω, disc q (T ω) ∂P) = (∫ ω, H ω ∂P)*(∫ ω, G (fun u => M.X u ω) ∂P)
  simp_rw [he]
  exact J
