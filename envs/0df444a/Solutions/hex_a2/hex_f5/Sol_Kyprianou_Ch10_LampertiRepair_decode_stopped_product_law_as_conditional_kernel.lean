-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.decode_stopped_product_law_as_conditional_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:52:03.765502+00:00
-- url     : https://prove2.me/submissions/90a657e6-e582-49eb-bab5-085a233e5794

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω S V U : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] [MeasurableSpace U]
    (P : Measure Ω) (Q : Measure V) [SFinite Q]
    (H : Ω → S) (W : Ω → V) (D : S × V → U)
    (hH : Measurable H) (hW : Measurable W) (hD : Measurable D)
    (hLaw : P.map (fun w => (H w,W w)) = (P.map H).prod Q)
    (A : Set S) (B : Set U) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P ((H ⁻¹' A) ∩ {w | D (H w,W w) ∈ B}) =
      ∫⁻ w in H ⁻¹' A, Q {v | D (H w,v) ∈ B} ∂P := by
  let G := fun w => (H w,W w)
  let C := (Prod.fst ⁻¹' A) ∩ D ⁻¹' B
  let k := fun s : S => Q {v | D (s,v) ∈ B}
  have hg : Measurable G := hH.prodMk hW
  have hc : MeasurableSet C := (measurable_fst hA).inter (hD hB)
  have hk : Measurable k := measurable_measure_prodMk_left (ν := Q) (hD hB)
  change P (G ⁻¹' C) = ∫⁻ w in H ⁻¹' A, k (H w) ∂P
  rw [← Measure.map_apply hg hc, show P.map G = (P.map H).prod Q from hLaw,
    Measure.prod_apply hc, ← setLIntegral_map hA hk hH, ← lintegral_indicator hA]
  apply lintegral_congr
  intro s
  change Q ((Prod.mk s) ⁻¹' C) = A.indicator k s
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs]
    congr 1
    ext v
    change (s ∈ A ∧ D (s,v) ∈ B) ↔ D (s,v) ∈ B
    simp [hs]
  · rw [indicator_of_notMem hs]
    have hEmpty : (Prod.mk s) ⁻¹' C = ∅ := by
      ext v
      change (s ∈ A ∧ D (s,v) ∈ B) ↔ False
      simp [hs]
    rw [hEmpty,measure_empty]
