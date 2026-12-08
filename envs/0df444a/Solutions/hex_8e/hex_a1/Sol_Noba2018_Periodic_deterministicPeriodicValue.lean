-- Prove2me | solution 1 for Noba2018.Periodic.deterministicPeriodicValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:35:46.036757+00:00
-- url     : https://prove2.me/submissions/5ae90936-d307-4524-80a9-7bb863550513

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b1.hex_9e.Thm_Noba2018_Periodic_deterministicPeriodicGeometry
import Theorems.hex_d1.hex_1f.Thm_Noba2018_Periodic_forwardWaitZeroDriftCash
import Theorems.hex_29.hex_86.Thm_Noba2018_Periodic_initialAndDriftCashAssembly
import Theorems.hex_ba.hex_6f.Thm_Noba2018_Periodic_expDiscountMoment

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (T : ℕ → Ω → ℝ≥0) (r q x : ℝ)
    (hT : IsObservationClock L r T) (hq : 0 < q) (hx : 0 ≤ x) (hc : 0 ≤ L.c)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (hPath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c*(t : ℝ))
    (hFirst : HasLaw (fun ω => (T 0 ω : ℝ)) (expMeasure r) P) :
    actualBarrier L q x 0 T = ENNReal.ofReal (r/(q+r)*(x+L.c/q)) := by
  let C := fun n ω => (T n ω : ℝ)
  let B := fun n ω => match n with | 0 => 0 | j+1 => C j ω
  have hb (n : ℕ) (ω : Ω) : B n ω = (match n with | 0 => 0 | j+1 => C j ω) := by
    cases n <;> rfl
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-q*y))) := by fun_prop
  have h0 : (∫⁻ ω, ENNReal.ofReal (Real.exp (-q*C 0 ω)) ∂P) =
      ENNReal.ofReal (r/(q+r)) :=
    (hFirst.lintegral_comp hm.aemeasurable).trans (expDiscountMoment q r hq hT.1)
  have hG : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal
      (Real.exp (-q*C n ω)*(C n ω-B n ω)) ∂P) = ENNReal.ofReal (r/(q+r)/q) := by
    simp_rw [hb,C]
    exact forwardWaitZeroDriftCash L r q hq T hT hCount
  have hbC (n : ℕ) (ω : Ω) : B n ω ≤ C n ω := by
    cases n with
    | zero => exact (T 0 ω).2
    | succ j => exact NNReal.coe_le_coe.mpr ((hT.2.2.1 ω).2.1.monotone (Nat.le_succ j))
  calc
    _ = ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-q*C n ω)*
        ((if n=0 then x else 0)+L.c*(C n ω-B n ω))) ∂P := by
        unfold actualBarrier policyValue
        apply lintegral_congr_ae
        filter_upwards [hPath] with ω hw
        obtain ⟨hpay,hruin⟩ :=
          deterministicPeriodicGeometry L T ω x hx hc hw (hT.2.2.1 ω).2.1 (hCount ω)
        simp_rw [hruin,le_top,if_true,hpay,hb,C]
        apply tsum_congr
        intro n
        cases n <;> rfl
    _ = _ := initialAndDriftCashAssembly P C B q r L.c x hq hT.1 hc hx
      (measurable_subtype_coe.comp (hT.2.1 0)) hbC h0 hG
