-- Prove2me | solution 1 for Kyprianou.Ch05.limitingPassageProbabilityPackageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:32:43.099954+00:00
-- url     : https://prove2.me/submissions/d9388446-f0cb-4c78-bf56-be564b90f134

import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Normalise the jump measure and the origin atom using the finite mean. -/
theorem solution
    (J : Measure (Real × Real)) (d m : Real) (hd : 0 ≤ d) (hm : 0 < m)
    (hMass : ENNReal.ofReal m = ENNReal.ofReal d + J univ)
    (hSupport : J (Ioi (0 : Real) ×ˢ Ioi (0 : Real))ᶜ = 0) :
    ∃ R : ProbabilityMeasure (Real × Real),
      (R : Measure (Real × Real)) ((Ioi (0 : Real) ×ˢ Ioi (0 : Real)) ∪ {(0,0)})ᶜ = 0 ∧
      ((R : Measure (Real × Real)) {(0,0)}).toReal = d/m ∧
      (∀ a b : Real, 0 < a → 0 ≤ b →
        ((R : Measure (Real × Real)) (Ioi a ×ˢ Ioi b)).toReal =
          (J (Ioi a ×ˢ Ioi b)).toReal / m) ∧
      (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
        (∫ p, f p ∂(R : Measure (Real × Real))) =
          d/m * f (0,0) + (1/m) * ∫ p, f p ∂J) := by
  classical
  let D : Set (Real × Real) := Ioi 0 ×ˢ Ioi 0
  let o : Real × Real := (0,0)
  let A : Measure (Real × Real) := ENNReal.ofReal d • Measure.dirac o
  let c := (ENNReal.ofReal m)⁻¹
  have hJfin : J univ < ⊤ := by
    calc
      J univ ≤ ENNReal.ofReal d + J univ := le_add_left le_rfl
      _ = ENNReal.ofReal m := hMass.symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasure J := ⟨hJfin⟩
  have : IsFiniteMeasure A := ⟨by simp [A,Measure.smul_apply]⟩
  have hc : c * ENNReal.ofReal m = 1 :=
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hm)) ENNReal.ofReal_ne_top
  let R : ProbabilityMeasure (Real × Real) :=
    ⟨c • (A + J), ⟨by
      rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply]
      have hAu : A univ = ENNReal.ofReal d := by simp [A,Measure.smul_apply]
      rw [hAu,← hMass,hc]⟩⟩
  have hco : c.toReal = 1/m := by
    simp [c,ENNReal.toReal_inv,ENNReal.toReal_ofReal hm.le,one_div]
  refine ⟨R,?_,?_,?_,?_⟩
  · change (c • (A+J)) (D ∪ {o})ᶜ = 0
    have hJ : J (D ∪ {o})ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr subset_union_left) hSupport
    have hA : A (D ∪ {o})ᶜ = 0 := by
      simp [A,Measure.smul_apply]
    rw [Measure.smul_apply,Measure.add_apply,hA,hJ,add_zero,smul_zero]
  · have hJo : J {o} = 0 := measure_mono_null (by
      intro p hp
      have hp' : p = o := hp
      subst p
      simp [o]) hSupport
    change ((c • (A+J)) {o}).toReal = _
    rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply,hJo,add_zero]
    have hAo : A {o} = ENNReal.ofReal d := by simp [A,Measure.smul_apply]
    rw [hAo,ENNReal.toReal_mul,hco,ENNReal.toReal_ofReal hd]
    ring
  · intro a b ha hb
    have hA : A (Ioi a ×ˢ Ioi b) = 0 := by
      simp [A,o,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_Ioi.prod measurableSet_Ioi),
        not_lt_of_ge ha.le]
    change ((c • (A+J)) (Ioi a ×ˢ Ioi b)).toReal = _
    rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply,hA,zero_add,ENNReal.toReal_mul,hco]
    ring
  · intro f hf
    obtain ⟨B,hB,hbound⟩ := hf.2
    have hAi : Integrable f A := (integrable_const B).mono' hf.1.aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hbound p)
    have hJi : Integrable f J := (integrable_const B).mono' hf.1.aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hbound p)
    change (∫ p, f p ∂(c • (A+J))) = _
    rw [integral_smul_measure,integral_add_measure hAi hJi]
    simp only [A,integral_smul_measure,integral_dirac,smul_eq_mul,hco,ENNReal.toReal_ofReal hd]
    ring
