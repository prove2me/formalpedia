-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.product_compensated_history_identity_from_early_and_late_sections
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:54:37.940478+00:00
-- url     : https://prove2.me/submissions/9115c6d0-443a-4256-9595-4e8dd4e80003

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (D : Set Ω) (C : Set (Ω × ξ)) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (M N : Ω × ξ → ℝ) (hM : Integrable M (P.prod Q)) (hN : Integrable N (P.prod Q))
    (hBefore :
      (∫ w in D, (∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q) ∂P) =
        ∫ w in D, (∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q) ∂P)
    (hAfter : ∀ᵐ w ∂(P.restrict Dᶜ),
      (∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q) =
        ∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q) :
    (∫ v in C, M v ∂(P.prod Q)) = ∫ v in C, N v ∂(P.prod Q) := by
  let U (w : Ω) := ∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q
  let V (w : Ω) := ∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q
  have hSection (w : Ω) : MeasurableSet {z : ξ | (w,z) ∈ C} :=
    hC.preimage (measurable_const.prodMk measurable_id)
  have fubini (G : Ω × ξ → ℝ) (hG : Integrable G (P.prod Q)) :
      Integrable (fun w => ∫ z in {z | (w,z) ∈ C}, G (w,z) ∂Q) P ∧
        (∫ v in C,G v ∂(P.prod Q)) = ∫ w, ∫ z in {z | (w,z) ∈ C}, G (w,z) ∂Q ∂P := by
    have hg : Integrable (C.indicator G) (P.prod Q) := hG.indicator hC
    have he (w : Ω) : (∫ z, C.indicator G (w,z) ∂Q) =
        ∫ z in {z | (w,z) ∈ C}, G (w,z) ∂Q := by
      rw [← integral_indicator (hSection w)]
      congr 1
    constructor
    · simpa only [he] using hg.integral_prod_left
    · rw [← integral_indicator hC, integral_prod _ hg]
      exact integral_congr_ae (Filter.Eventually.of_forall he)
  obtain ⟨hU,eU⟩ := fubini M hM
  obtain ⟨hV,eV⟩ := fubini N hN
  rw [eU,eV]
  change (∫ w, U w ∂P) = ∫ w, V w ∂P
  rw [← integral_add_compl hD hU, ← integral_add_compl hD hV]
  rw [hBefore,integral_congr_ae hAfter]
