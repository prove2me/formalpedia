-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialCreepingMomentProductTransferV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:40:34.279677+00:00
-- url     : https://prove2.me/submissions/b253c8f1-b9b0-48ce-be94-565b4cfb205a

import Theorems.hex_00.hex_9d.Thm_Kyprianou_Ch05_unkilledCreepingMomentPathKernelV1
import Theorems.hex_55.hex_5b.Thm_Kyprianou_Ch05_creepingDiscountKernelV1
import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (hKilled : IsKilledSubordinator P Y death 0)
    (Q : Measure (WithTop NNReal)) [IsProbabilityMeasure Q]
    (alpha x : ℝ) (ha : 0 ≤ alpha) (hx : 0 < x)
    (hProd : IsKilledSubordinator (P.prod Q)
      (fun t (p : Omega × WithTop NNReal) => Y t p.1) Prod.snd alpha) :
    exponentialCreepingMoment P Y death alpha x =
      creepingProbability (P.prod Q) (fun t (p : Omega × WithTop NNReal) => Y t p.1)
        Prod.snd x  := by
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  obtain ⟨K,hKm,hK,hKI⟩ := creepingDiscountKernelV1 (P.prod Q)
    (fun t (p : Omega × WithTop NNReal) => Y t p.1) Prod.snd alpha hProd T hTm hT E hEm hE
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hmap : (P.prod Q).map (W ∘ Prod.fst) = P.map W := by
    rw [← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable,hp.map_eq]
    rw [hp.map_eq]
    exact hW
  have h := hKI x hx
  change (∫⁻ f, K (x,f) ∂((P.prod Q).map (W ∘ Prod.fst))) = _ at h
  rw [hmap] at h
  rw [unkilledCreepingMomentPathKernelV1 P Y death hKilled T hTm hT E hEm hE alpha x ha hx]
  have he : (∫⁻ f, K (x,f) ∂(P.map W)) =
      ∫⁻ f, if E (f,(T (x,f)).toNNReal) = x ∧ T (x,f) ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-alpha*(T (x,f)).toReal)) else 0 ∂(P.map W) := by
    apply lintegral_congr
    intro f
    rw [hK]
    simp [hx,and_comm]
  rw [← he,h,ENNReal.toReal_ofReal (creepingProbabilityRangeV1 _ _ _ x).1]
