-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_late_splice_compensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:19:25.555104+00:00
-- url     : https://prove2.me/submissions/01c74d49-07f3-4744-98cf-1e3ad5f51a0c

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Theorems.hex_84.hex_0e.Thm_Kyprianou_Ch10_LampertiRepair_post_splice_compensated_test_difference_is_shifted_copy_difference

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {ξ : Type} [MeasurableSpace ξ]
    (Q : Measure ξ) [IsFiniteMeasure Q]
    (H G : ℝ × ξ → ℝ) (ψ a b l : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hl : l < a)
    (C : Set ξ)
    (hH : ∀ t : ℝ, Integrable (fun z => H (t,z)) Q)
    (hJ : ∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod Q))
    (hG : ∀ t : ℝ, Integrable (fun z => G (t,z)) Q)
    (hGJ : Integrable G ((volume.restrict (Ioc (a-l) (b-l))).prod Q))
    (hSplice : ∀ᵐ z ∂Q, ∀ t > l, H (t,z) = G (t-l,z))
    (hCopy :
      (∫ z in C, G (b-l,z) - ψ * (∫ t in a-l..b-l, G (t,z)) ∂Q) =
        ∫ z in C, G (a-l,z) ∂Q) :
    (∫ z in C, H (b,z) - ψ * (∫ t in (0:ℝ)..b,H (t,z)) ∂Q) =
      ∫ z in C, H (a,z) - ψ * (∫ t in (0:ℝ)..a,H (t,z)) ∂Q := by
  let M (t : ℝ) (z : ξ) := H (t,z) - ψ * (∫ u in (0:ℝ)..t, H (u,z))
  have hM (t : ℝ) (ht : 0 ≤ t) : Integrable (M t) Q := by
    refine (hH t).sub (?_ : Integrable _ Q)
    have hI : Integrable (fun z => ∫ u in (0:ℝ)..t, H (u,z)) Q := by
      simpa only [intervalIntegral.integral_of_le ht] using (hJ 0 t).integral_prod_right
    exact hI.const_mul ψ
  have hComp : Integrable (fun z => G (b-l,z) - ψ * (∫ t in a-l..b-l, G (t,z))) Q := by
    refine (hG _).sub (?_ : Integrable _ Q)
    have hI : Integrable (fun z => ∫ t in a-l..b-l,G (t,z)) Q := by
      simpa only [intervalIntegral.integral_of_le (sub_le_sub_right hab l)] using hGJ.integral_prod_right
    exact hI.const_mul ψ
  have secs (s t : ℝ) (hst : s ≤ t) : ∀ᵐ z ∂Q, IntervalIntegrable (fun u => H (u,z)) volume s t := by
    have H₀ := (integrable_prod_iff (hJ s t).swap.aestronglyMeasurable).mp (hJ s t).swap
    filter_upwards [H₀.1] with z hz
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hz
  have eqDiff : (fun z => M b z - M a z) =ᵐ[Q.restrict C] fun z =>
      (G (b-l,z) - ψ * (∫ t in a-l..b-l, G (t,z))) - G (a-l,z) := by
    apply ae_restrict_of_ae
    filter_upwards [secs 0 a ha,secs a b hab,hSplice] with z hz hz' HZ
    have h := Kyprianou.Ch10.LampertiRepair.post_splice_compensated_test_difference_is_shifted_copy_difference (fun t => H (t,z)) (fun t => G (t,z)) ψ a b l ha hab hl hz hz' HZ
    dsimp only [M]
    linarith
  change (∫ z in C, M b z ∂Q) = ∫ z in C, M a z ∂Q
  rw [← sub_eq_zero,← integral_sub (hM b (ha.trans hab)).integrableOn (hM a ha).integrableOn,
    integral_congr_ae eqDiff,integral_sub hComp.integrableOn (hG _).integrableOn,hCopy,sub_self]
