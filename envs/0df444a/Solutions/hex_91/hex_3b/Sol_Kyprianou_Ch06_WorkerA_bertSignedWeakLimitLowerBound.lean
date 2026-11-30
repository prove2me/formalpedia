-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertSignedWeakLimitLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:24:02.913596+00:00
-- url     : https://prove2.me/submissions/0de918bd-3bea-41b8-beba-3f7cfaa05fcc

import Theorems.hex_02.hex_40.Thm_Kyprianou_Ch06_WorkerA_bertUnnormalisedFiniteIntensityLower
import Mathlib.MeasureTheory.Measure.Portmanteau
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- The signed finite intensity lower bound survives increasing finite restrictions. -/
theorem solution (mu nu : Measure Real) (e d : Nat → Real)
    (he : ∀ n, 0 < e n) (hd : ∀ n, 0 < d n)
    (hfin : ∀ x > 0, mu (Ici x) < ⊤ ∧ nu (Ici x) < ⊤)
    (Q : Nat → ProbabilityMeasure Real) (M : ProbabilityMeasure Real)
    (hQ : ∀ n, (Q n : Measure Real) = KSATSingleFlip.Connect.compoundPoisson
      (mu.restrict (Ici (e n)) + (nu.restrict (Ici (d n))).map (fun x : Real => -x)))
    (hlim : Tendsto Q atTop (𝓝 M))
    (a b : Real) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
    (hea : ∀ᶠ n in atTop, e n ≤ a)
    (hcap : (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min b u) ∂nu) < ⊤) :
    (1-Real.exp (-(mu.real (Ici a)))) *
      (1-(∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min b u) ∂nu).toReal / b) ≤
      (M : Measure Real).real (Ioi 0) := by
  let c := (1-Real.exp (-(mu.real (Ici a)))) *
    (1-(∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min b u) ∂nu).toReal / b)
  have hc : ∀ᶠ n in atTop, ENNReal.ofReal c ≤ (Q n : Measure Real) (Ici (a-b)) := by
    filter_upwards [hea] with n hn
    let U := mu.restrict (Ici (e n))
    let V := nu.restrict (Ici (d n))
    letI : IsFiniteMeasure U := ⟨by simpa [U,Measure.restrict_apply_univ] using (hfin _ (he n)).1⟩
    letI : IsFiniteMeasure V := ⟨by simpa [V,Measure.restrict_apply_univ] using (hfin _ (hd n)).2⟩
    have hU : ∀ᵐ x ∂U, 0 < x := ae_restrict_of_forall_mem measurableSet_Ici
      (fun x hx => (he n).trans_le hx)
    have hV : ∀ᵐ x ∂V, 0 < x := ae_restrict_of_forall_mem measurableSet_Ici
      (fun x hx => (hd n).trans_le hx)
    have h := Kyprianou.Ch06.WorkerA.bertUnnormalisedFiniteIntensityLower U V hU hV a b hb
    have htail : U.real (Ici a) = mu.real (Ici a) := by
      simp only [U,measureReal_def,Measure.restrict_apply measurableSet_Ici]
      rw [inter_eq_left.mpr (Ici_subset_Ici.mpr hn)]
    have hmoment : (∫⁻ u, ENNReal.ofReal (min b u) ∂V).toReal ≤
        (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min b u) ∂nu).toReal :=
      ENNReal.toReal_mono hcap.ne (lintegral_mono_set (fun x hx => (hd n).trans_le hx))
    have hfactor : 0 ≤ 1-Real.exp (-(mu.real (Ici a))) := by
      have hh : Real.exp (-(mu.real (Ici a))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
      linarith
    rw [htail,← hQ n] at h
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hmoment hb.le) 1) hfactor).trans h
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
    (isClosed_Ici : IsClosed (Ici (a-b)))
  have hlow : ENNReal.ofReal c ≤ atTop.limsup (fun n => (Q n : Measure Real) (Ici (a-b))) :=
    (le_liminf_of_le (f := atTop) (u := fun n => (Q n : Measure Real) (Ici (a-b))) (h := hc)).trans
      (liminf_le_limsup)
  have hsub : Ici (a-b) ⊆ Ioi (0 : Real) := fun x hx => (sub_pos.mpr hab).trans_le hx
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
    (hlow.trans (hl.trans (measure_mono hsub)))
