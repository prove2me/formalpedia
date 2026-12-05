-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_6_gaussian_strict_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:39:31.692248+00:00
-- url     : https://prove2.me/submissions/2ba6d069-806c-4674-a67c-16c4db989a65

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Theorems.hex_a8.hex_2d.Thm_Kyprianou_Ch08_StageB_source_gaussian_lower_creeping_transform
import Theorems.hex_14.hex_61.Thm_Kyprianou_Ch08_StageB_source_scale_derivative_of_laplace_density


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (x : ℝ) (hx : x < 0) (hσ : 0 < D.gaussianCoefficient ^ 2) :
    HasDerivWithinAt (W 0)
      (derivWithin (W 0) (Ici (-x)) (-x))
      (Ici (-x)) (-x) ∧
    (P {ω | postPassageValue D.X (tauMinus D.X x ω) ω = some x}).toReal =
      D.gaussianCoefficient ^ 2 / 2 *
       (derivWithin (W 0) (Ici (-x)) (-x) - Phi ψ 0 * W 0 (-x)) := by
  let p := fun a : ℝ => (P {ω | postPassageValue D.X
    (tauMinus D.X (-a) ω) ω = some (-a)}).toReal
  let c := D.gaussianCoefficient ^ 2 / 2
  let G : ℝ → ℝ := fun a => p a / c
  have hc : 0 < c := div_pos hσ (by positivity)
  obtain ⟨hpc, hpt⟩ := source_gaussian_lower_creeping_transform P D ψ W hψ hW hσ
  have hGcont : ContinuousOn G (Ici 0) := hpc.div_const c
  have hGnonneg (a : ℝ) (_ : a ∈ Ici (0 : ℝ)) : 0 ≤ G a :=
    div_nonneg ENNReal.toReal_nonneg hc.le
  have hGt (β : ℝ) (hβ : Phi ψ 0 < β) :
      IntegrableOn (fun a : ℝ => Real.exp (-β * a) * G a) (Ioi 0) ∧
      (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * G a ∂volume) =
        (β - Phi ψ 0) / ψ β := by
    have hI := (hpt β hβ).1
    have hL := (hpt β hβ).2
    change (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * p a ∂volume) =
      c * ((β - Phi ψ 0) / ψ β) at hL
    simp only [G, ← mul_div_assoc]
    refine ⟨hI.div_const c, ?_⟩
    rw [integral_div, hL, mul_comm c, mul_div_cancel_right₀ _ hc.ne']
  have H := source_scale_derivative_of_laplace_density ψ (W 0) G
    (hW 0 le_rfl) hGcont hGnonneg hGt (-x) (neg_pos.mpr hx)
  have Hw := H.hasDerivWithinAt (s := Ici (-x))
  have Hder := Hw.derivWithin (uniqueDiffOn_Ici (-x) (-x) self_mem_Ici)
  rw [Hder]
  refine ⟨Hw, ?_⟩
  change (P {ω | postPassageValue D.X (tauMinus D.X x ω) ω = some x}).toReal =
    c * (Phi ψ 0 * W 0 (-x) + G (-x) - Phi ψ 0 * W 0 (-x))
  rw [show Phi ψ 0 * W 0 (-x) + G (-x) - Phi ψ 0 * W 0 (-x) = G (-x) by ring]
  change _ = c * (p (-x) / c)
  rw [← mul_div_assoc, mul_comm c, mul_div_cancel_right₀ _ hc.ne']
  simp only [p, neg_neg]
