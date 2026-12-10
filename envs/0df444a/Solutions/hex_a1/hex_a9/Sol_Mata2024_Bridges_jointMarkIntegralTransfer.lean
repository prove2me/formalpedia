-- Prove2me | solution 1 for Mata2024.Bridges.jointMarkIntegralTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:42:33.070764+00:00
-- url     : https://prove2.me/submissions/3e298c28-1460-4124-bfec-ae6723c88cab

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Λ Ξ S : Type} [MeasurableSpace Λ] [MeasurableSpace Ξ] [MeasurableSpace S]
    (Q : Measure Λ) (R : Measure Ξ) (μ : Measure S)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [IsProbabilityMeasure μ]
    (Z : Ξ→S) (hZ : AEMeasurable Z R) (hLaw : R.map Z=μ)
    (K : Λ×S→ℝ) (hmK : Measurable K) :
    (∫ p : Λ×Ξ,K (p.1,Z p.2) ∂Q.prod R) = ∫ p,K p ∂Q.prod μ := by
  let W := hZ.mk Z
  have hw : Measurable W := hZ.measurable_mk
  have he : Z=ᵐ[R] W := hZ.ae_eq_mk
  have hM : R.map W=μ := (Measure.map_congr he.symm).trans hLaw
  let F (p : Λ×Ξ) := (p.1,W p.2)
  have hmF : Measurable F := measurable_fst.prodMk (hw.comp measurable_snd)
  have HM : (Q.prod R).map F=Q.prod μ := by
    have H := Measure.map_prod_map Q R measurable_id hw
    change (Q.map id).prod (R.map W)=(Q.prod R).map F at H
    rw [Measure.map_id,hM] at H
    exact H.symm
  have E : ∀ᵐ p ∂Q.prod R,K (p.1,Z p.2)=K (F p) :=
    (Measure.quasiMeasurePreserving_snd.ae he).mono (by intro p hp; simp only [F,hp])
  rw [integral_congr_ae E,← integral_map hmF.aemeasurable hmK.aestronglyMeasurable,HM]
