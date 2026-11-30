-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensityLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:46:43.228141+00:00
-- url     : https://prove2.me/submissions/2d3eb78a-1211-43ca-a04d-029f76837dd1

import Theorems.hex_d1.hex_03.Thm_Kyprianou_Ch06_WorkerA_bertPositiveCompoundPoissonLargeMarkLower
import Theorems.hex_aa.hex_e7.Thm_Kyprianou_Ch06_WorkerA_bertPositiveCompoundPoissonCappedUpper
import Theorems.hex_2b.hex_cd.Thm_Kyprianou_Ch06_WorkerA_bertSignedCompoundPoissonIndependentLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

/-- A large positive jump and a small independent negative sum force a positive margin. -/
theorem solution (F G : Measure Real) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : ∀ᵐ x ∂F, 0 ≤ x) (hG : ∀ᵐ x ∂G, 0 ≤ x)
    (r s : NNReal) (a b : Real) (hb : 0 < b) :
    (1 - Real.exp (-(r : Real) * F.real (Ici a))) *
      (1 - (s : Real) * (∫⁻ u, ENNReal.ofReal (min b u) ∂G).toReal / b) ≤
    (KSATSingleFlip.Connect.compoundPoisson
      ((r : ENNReal) • F + ((s : ENNReal) • G).map (fun x : Real => -x))).real
      (Ici (a-b)) := by
  let U := KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)
  let V := KSATSingleFlip.Connect.compoundPoisson ((s : ENNReal) • G)
  letI : IsFiniteMeasure ((r : ENNReal) • F) := ⟨by simp [Measure.smul_apply]⟩
  letI : IsFiniteMeasure ((s : ENNReal) • G) := ⟨by simp [Measure.smul_apply]⟩
  letI : IsProbabilityMeasure U := ⟨KSATSingleFlip.Connect.compound_poisson_probability _⟩
  letI : IsProbabilityMeasure V := ⟨KSATSingleFlip.Connect.compound_poisson_probability _⟩
  have hp := Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonLargeMarkLower F hF r a
  have hn := Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonCappedUpper G hG s b hb
  have hfin : (∫⁻ u, ENNReal.ofReal (min b u) ∂G) ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _u, ENNReal.ofReal b ∂G :=
        lintegral_mono fun u => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ < ⊤ := by simp
  have hnr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hn
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le,ENNReal.toReal_mul,
    ENNReal.coe_toReal] at hnr
  change b * V.real (Ici b) ≤ _ at hnr
  have hv : V.real (Ici b) ≤ (s : Real) * (∫⁻ u, ENNReal.ofReal (min b u) ∂G).toReal / b :=
    (le_div_iff₀ hb).2 (by rw [mul_comm (V.real (Ici b)) b]; exact hnr)
  have hcomp := measureReal_compl (μ := V) (s := Ici b) measurableSet_Ici
  rw [compl_Ici] at hcomp
  have htotal : V.real univ = 1 := by simp [measureReal_def]
  rw [htotal] at hcomp
  have hlow : 1 - (s : Real) * (∫⁻ u, ENNReal.ofReal (min b u) ∂G).toReal / b ≤
      V.real (Iio b) := by linarith
  have hpos : 0 ≤ 1 - Real.exp (-(r : Real) * F.real (Ici a)) := by
    have hh : -(r : Real) * F.real (Ici a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.coe_nonneg) ENNReal.toReal_nonneg
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr hh)
  rw [Kyprianou.Ch06.WorkerA.bertSignedCompoundPoissonIndependentLaw]
  change _ ≤ ((U.prod V).map (fun p : Real × Real => p.1-p.2)).real _
  change _ ≤ (((U.prod V).map (fun p : Real × Real => p.1-p.2)) (Ici (a-b))).toReal
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  calc
    _ ≤ U.real (Ici a) * V.real (Iio b) := by
      calc
        _ ≤ (1 - Real.exp (-(r : Real) * F.real (Ici a))) * V.real (Iio b) :=
          mul_le_mul_of_nonneg_left hlow hpos
        _ ≤ _ := mul_le_mul_of_nonneg_right hp ENNReal.toReal_nonneg
    _ = (U.prod V (Ici a ×ˢ Iio b)).toReal := by
      rw [Measure.prod_prod,ENNReal.toReal_mul]
      rfl
    _ ≤ _ := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      rintro ⟨u,v⟩ ⟨hu,hv⟩
      change a ≤ u at hu
      change v < b at hv
      change a-b ≤ u-v
      linarith
