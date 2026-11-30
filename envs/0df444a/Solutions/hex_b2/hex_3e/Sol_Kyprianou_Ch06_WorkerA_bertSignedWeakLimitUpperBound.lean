-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertSignedWeakLimitUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:25:26.779881+00:00
-- url     : https://prove2.me/submissions/bac6861b-a42a-42c7-a5fd-b04035644da6

import Theorems.hex_3a.hex_d3.Thm_Kyprianou_Ch06_WorkerA_bertUnnormalisedFiniteIntensitySuppression
import Mathlib.MeasureTheory.Measure.Portmanteau
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- A uniform signed finite-region upper bound persists at the weak limit. -/
theorem solution (mu nu : Measure Real) (e d : Nat → Real)
    (he : ∀ n, 0 < e n) (hd : ∀ n, 0 < d n)
    (hfin : ∀ x > 0, mu (Ici x) < ⊤ ∧ nu (Ici x) < ⊤)
    (Q : Nat → ProbabilityMeasure Real) (M : ProbabilityMeasure Real)
    (hQ : ∀ n, (Q n : Measure Real) = KSATSingleFlip.Connect.compoundPoisson
      (mu.restrict (Ici (e n)) + (nu.restrict (Ici (d n))).map (fun x : Real => -x)))
    (hlim : Tendsto Q atTop (𝓝 M))
    (B : Real → Real)
    (hB : ∀ᶠ n in atTop, ∀ᵐ x ∂mu.restrict (Ici (e n)),
      (Real.exp 1 - 1) * (∫⁻ u in Ici (e n), ENNReal.ofReal (min x u) ∂mu).toReal -
      (1-Real.exp (-1)) * (∫⁻ u in Ici (d n), ENNReal.ofReal (min x u) ∂nu).toReal ≤ -B x*x) :
    (M : Measure Real) (Ioi 0) ≤
      ∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x)) ∂mu := by
  let C := ∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x)) ∂mu
  have hc : ∀ᶠ n in atTop, (Q n : Measure Real) (Ioi 0) ≤ C := by
    filter_upwards [hB] with n hn
    let U := mu.restrict (Ici (e n))
    let V := nu.restrict (Ici (d n))
    letI : IsFiniteMeasure U := ⟨by simpa [U,Measure.restrict_apply_univ] using (hfin _ (he n)).1⟩
    letI : IsFiniteMeasure V := ⟨by simpa [V,Measure.restrict_apply_univ] using (hfin _ (hd n)).2⟩
    have hU : ∀ᵐ x ∂U, 0 < x := ae_restrict_of_forall_mem measurableSet_Ici
      (fun x hx => (he n).trans_le hx)
    have hV : ∀ᵐ x ∂V, 0 < x := ae_restrict_of_forall_mem measurableSet_Ici
      (fun x hx => (hd n).trans_le hx)
    have h := Kyprianou.Ch06.WorkerA.bertUnnormalisedFiniteIntensitySuppression U V hU hV B hn
    rw [hQ n]
    exact h.trans (lintegral_mono_set (fun x hx => (he n).trans_le hx))
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (isOpen_Ioi : IsOpen (Ioi (0 : Real)))
  exact hl.trans ((liminf_le_limsup).trans (limsup_le_of_le (h := hc)))
