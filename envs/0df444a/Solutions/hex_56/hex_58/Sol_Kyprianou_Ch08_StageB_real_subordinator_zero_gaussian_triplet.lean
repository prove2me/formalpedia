-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.real_subordinator_zero_gaussian_triplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:04:34.07323+00:00
-- url     : https://prove2.me/submissions/353cd4e2-d1c4-419d-a67b-2d36ac300629

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_e4.hex_43.Thm_Kyprianou_subordinatorCriterionCh02V3
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch01 Kyprianou.Ch06

/-- A real subordinator directly supplies its zero-Gaussian
Chapter 6 triplet, with only positive finite-variation jumps. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsLevyProcess S P) (hM : ∀ t, Measurable (S t))
    (hMon : ∀ᵐ w ∂P, Monotone (fun t => S t w)) :
    ∃ (b : ℝ) (ν : Measure ℝ), IsLevyKhintchineTriplet P S b 0 ν ∧
      ν (Iio 0) = 0 ∧ IntegrableOn (fun z : ℝ => min 1 |z|) (Ioi 0) ν := by
  have hR := Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource P S hS hM
  obtain ⟨b, v, ν, hT⟩ := Kyprianou.Ch06.WorkerA.realLevyTripletExists P S hR
  let sg : ℝ≥0 := Real.toNNReal (Real.sqrt (v : ℝ))
  have hsg : sg ^ 2 = v := by
    apply NNReal.eq
    push_cast
    have he : (sg : ℝ) = Real.sqrt (v : ℝ) :=
      Real.coe_toNNReal _ (Real.sqrt_nonneg _)
    rw [he, Real.sq_sqrt (by positivity : 0 ≤ (v : ℝ))]
  have hν : IsLevyMeasure ν := ⟨hT.1, hT.2.1⟩
  have hChar (t : ℝ≥0) (ξ : ℝ) :
      charFun (P.map (S t)) ξ =
        Complex.exp ((↑(t : ℝ) : ℂ) * levyTripleExponent
          ⟨-(-b), sg ^ 2, ν, hν⟩ ξ) := by
    rw [charFun_apply_real, integral_map (hM t).aemeasurable (by fun_prop)]
    have hK : levyCompensatedIntegrand ξ =
        (fun z : ℝ => Complex.exp (Complex.I * (↑(ξ * z) : ℂ)) - 1 -
          (if |z| < 1 then Complex.I * (↑(ξ * z) : ℂ) else 0)) := by
      funext z
      have he : (z : ℂ) * (ξ : ℂ) * Complex.I =
          Complex.I * (↑(ξ * z) : ℂ) := by push_cast; ring
      by_cases hz : |z| < 1 <;> simp [levyCompensatedIntegrand, hz, he]
    have hh := hT.2.2.2 t ξ
    have he : (fun w => Complex.exp ((ξ : ℂ) * (S t w : ℂ) * Complex.I)) =
        (fun w => Complex.exp (Complex.I * (↑(ξ * S t w) : ℂ))) := by
      funext w
      congr 1
      push_cast
      ring
    rw [he]
    simpa only [levyTripleExponent, hK, neg_neg, hsg] using hh
  obtain ⟨hn, hs, hi, _⟩ :=
    (Kyprianou.subordinatorCriterionCh02V3 (-b) sg ν hν P S hS hChar).mp hMon
  have hv0 : v = 0 := by rw [← hsg, hs]; simp
  exact ⟨b, ν, by simpa only [hv0] using hT, hn, hi⟩
