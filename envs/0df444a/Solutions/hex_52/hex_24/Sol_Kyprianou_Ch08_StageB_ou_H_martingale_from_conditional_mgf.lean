-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.ou_H_martingale_from_conditional_mgf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:56:50.595818+00:00
-- url     : https://prove2.me/submissions/7f42ecd1-b8a2-4e3d-8d25-9cd29c2a1b73

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic
import Theorems.hex_cd.hex_fd.Thm_Kyprianou_Ch08_StageB_mellin_mixed_transition_from_event_mgf

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false


theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ)
    (hY : ∀ t, @Measurable Ω ℝ (F t) inferInstance (Y t))
    (A : ℝ → ℝ) (hA : Measurable A) (r ν : ℝ)
    (hJoint : ∀ t, Integrable (fun p : Ω × ℝ =>
      Real.exp (p.2 * Y t p.1 - A p.2) * p.2 ^ (ν-1))
        (P.prod (volume.restrict (Ioi (0 : ℝ)))))
    (hCond : ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (B : Set Ω), @MeasurableSet Ω (F s) B →
      ∀ v : ℝ, 0 < v →
        let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
        (∫ w in B, Real.exp (v*Y t w) ∂P) =
          Real.exp (A v-A (c*v)) * ∫ w in B, Real.exp ((c*v)*Y s w) ∂P) :
    Martingale (fun (t : ℝ≥0) w => Real.exp (-(r*ν)*(t:ℝ)) *
      (∫ v in Ioi (0 : ℝ), Real.exp (v*Y t w-A v)*v^(ν-1) ∂volume)) F P := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let K (x v : ℝ) := Real.exp (v*x-A v)*v^(ν-1)
  let H (x : ℝ) := ∫ v, K x v ∂μ
  let M (t : ℝ≥0) (w : Ω) := Real.exp (-(r*ν)*(t:ℝ))*H (Y t w)
  have hKM : Measurable (fun p : ℝ × ℝ => K p.1 p.2) := by dsimp [K]; fun_prop
  have hHM : Measurable H := hKM.stronglyMeasurable.integral_prod_right'.measurable
  have hAd : StronglyAdapted F M := fun t =>
    (measurable_const.mul (hHM.comp (hY t))).stronglyMeasurable
  have hInt (t : ℝ≥0) : Integrable (M t) P :=
    (hJoint t).integral_prod_left.const_mul _
  have hSets (s t : ℝ≥0) (hst : s ≤ t) (B : Set Ω) (hB : @MeasurableSet Ω (F s) B) :
      (∫ w in B, M t w ∂P) = ∫ w in B, M s w ∂P := by
    let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
    have hc : 0 < c := Real.exp_pos _
    have hJ (u : ℝ≥0) : Integrable (fun p : Ω × ℝ => K (Y u p.1) p.2)
        ((P.restrict B).prod μ) :=
      (hJoint u).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hH := Kyprianou.Ch08.StageB.mellin_mixed_transition_from_event_mgf
      (P.restrict B) (Y s) (Y t) A c ν hc (hJ s) (hJ t) (hCond s t hst B hB)
    change (∫ w in B, H (Y t w) ∂P) = c^(-ν)*(∫ w in B, H (Y s w) ∂P) at hH
    have hExp : Real.exp (-(r*ν)*(t:ℝ))*c^(-ν) = Real.exp (-(r*ν)*(s:ℝ)) := by
      rw [Real.rpow_def_of_pos hc]
      have hl : Real.log c = -r*((t:ℝ)-(s:ℝ)) := Real.log_exp _
      rw [hl, ← Real.exp_add]
      congr 1
      ring
    dsimp [M]
    rw [integral_const_mul, integral_const_mul, hH, ← mul_assoc, hExp]
  refine ⟨hAd,?_⟩
  intro s t hst
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hInt t)
    (fun B _ _ => (hInt s).integrableOn)
    (fun B hB _ => (hSets s t hst B hB).symm)
    (hAd s).aestronglyMeasurable).symm

