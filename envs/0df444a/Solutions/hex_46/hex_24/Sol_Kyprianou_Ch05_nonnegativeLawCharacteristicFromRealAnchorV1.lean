-- Prove2me | solution 1 for Kyprianou.Ch05.nonnegativeLawCharacteristicFromRealAnchorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:27:03.491711+00:00
-- url     : https://prove2.me/submissions/74e9e251-739d-40bd-a005-09a9e6c7dcac

import Theorems.hex_cd.hex_49.Thm_Kyprianou_Ch02_nonnegativeLawComplexLaplaceAnalyticV1
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_28.hex_ad.Thm_Kyprianou_Ch05_rightHalfPlaneRealAxisUniquenessV1
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (hM : M (Iio (0 : ℝ)) = 0)
    (Pi : Measure ℝ) (hi : Integrable (fun x : ℝ => min (1 : ℝ) |x|) (Pi.restrict (Ioi 0)))
    (d : ℝ) (hd : 0 ≤ d) (t : NNReal)
    (ha : ∀ x : ℝ, 0 < x → (∫ y, Complex.exp (-(x : ℂ) * (y : ℂ)) ∂M) =
      Complex.exp (-((t : ℝ) : ℂ) * ((d : ℂ) * (x : ℂ) +
        ∫ y in Ioi (0 : ℝ), (1 - Complex.exp (-(x : ℂ) * (y : ℂ))) ∂Pi)))
    (u : ℝ) : charFun M u =
      Complex.exp (((t : ℝ) : ℂ) *
        (∫ y in Ioi (0 : ℝ), (Complex.exp (Complex.I * ((u*y : ℝ) : ℂ)) - 1) ∂Pi)
        + ((d*(t : ℝ)*u : ℝ) : ℂ)*Complex.I) := by
  let f : ℂ → ℂ := fun z => ∫ y, Complex.exp (-z * (y : ℂ)) ∂M
  let g : ℂ → ℂ := fun z => Complex.exp (-((t : ℝ) : ℂ) *
    ((d : ℂ) * z + ∫ y in Ioi (0 : ℝ), (1 - Complex.exp (-z * (y : ℂ))) ∂Pi))
  have hf := Kyprianou.Ch02.nonnegativeLawComplexLaplaceAnalyticV1 M hM
  have hg := Kyprianou.Ch02.subordinatorExponentComplexLaplaceAnalyticV1 Pi hi d hd t
  have he := rightHalfPlaneRealAxisUniquenessV1 f g hf.1 hg.1 ha
    (-(u : ℂ) * Complex.I) (by simp)
  dsimp [f,g] at he
  rw [charFun_apply_real]
  have hleft : (fun y : ℝ => Complex.exp ((u : ℂ)*(y : ℂ)*Complex.I)) =
      fun y : ℝ => Complex.exp (-(-(u : ℂ)*Complex.I)*(y : ℂ)) := by
    funext y
    congr 1
    ring
  rw [hleft,he]
  have hr : (fun y : ℝ => 1 - Complex.exp (-(-(u : ℂ)*Complex.I)*(y : ℂ))) =
      fun y => -(Complex.exp (Complex.I*((u*y : ℝ) : ℂ))-1) := by
    funext y
    have h : -(-(u : ℂ)*Complex.I)*(y : ℂ) = Complex.I*((u*y : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h]
    ring
  rw [hr,integral_neg]
  congr 1
  push_cast
  ring
