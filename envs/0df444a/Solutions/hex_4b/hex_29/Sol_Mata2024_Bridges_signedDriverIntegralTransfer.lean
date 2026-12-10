-- Prove2me | solution 1 for Mata2024.Bridges.signedDriverIntegralTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:43:50.449611+00:00
-- url     : https://prove2.me/submissions/e64eef1a-99cb-4a63-bd2a-074ed2a1c344

import Mathlib
open MeasureTheory
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω Λ Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Λ) (R : Measure Ξ)
    (X : Ω→(ℝ≥0→ℝ)) (Y : Λ→(ℝ≥0→ℝ)) (J : Ξ→(ℝ≥0→ℝ))
    (hX : Measurable X) (hY : Measurable Y) (hJ : Measurable J)
    (e : ℝ) (he : e*e=1)
    (hLaw : P.map (fun ω t => e*X ω t)=(Q.prod R).map (fun p : Λ×Ξ => fun t => Y p.1 t+J p.2 t))
    (A : (ℝ≥0→ℝ)→ℝ) (hA : Measurable A) :
    (∫ ω,A (X ω) ∂P) = ∫ p : Λ×Ξ,A (fun t => e*(Y p.1 t+J p.2 t)) ∂Q.prod R := by
  let S (p : ℝ≥0→ℝ) (t : ℝ≥0) := e*p t
  let V (p : Λ×Ξ) (t : ℝ≥0) := Y p.1 t + J p.2 t
  have hS : Measurable S := measurable_pi_lambda _ fun t => (show Measurable (fun p : ℝ≥0→ℝ => p t) from measurable_pi_apply t).const_mul e
  have hV : Measurable V := measurable_pi_lambda _ fun t =>
    ((measurable_pi_apply t).comp (hY.comp measurable_fst)).add
      ((measurable_pi_apply t).comp (hJ.comp measurable_snd))
  have C := congrArg (Measure.map S) hLaw
  change (P.map (S ∘ X)).map S=((Q.prod R).map V).map S at C
  rw [Measure.map_map hS (hS.comp hX),Measure.map_map hS hV] at C
  have E : S ∘ S ∘ X = X := by
    funext ω t
    change e*(e*X ω t)=X ω t
    rw [← mul_assoc,he,one_mul]
  change P.map (S ∘ S ∘ X) = _ at C
  rw [E] at C
  rw [← integral_map hX.aemeasurable hA.aestronglyMeasurable,C,
    integral_map (hS.comp hV).aemeasurable hA.aestronglyMeasurable]
  rfl
