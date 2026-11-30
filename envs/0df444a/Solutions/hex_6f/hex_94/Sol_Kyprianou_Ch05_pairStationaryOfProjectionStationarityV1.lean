-- Prove2me | solution 1 for Kyprianou.Ch05.pairStationaryOfProjectionStationarityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:37:37.497079+00:00
-- url     : https://prove2.me/submissions/adabe612-0144-489e-bbb6-9223a64dd859

import Mathlib
import Theorems.hex_ca.hex_2f.Thm_Kyprianou_Ch05_bivariateLawEqOfProjectionCharV1
open Kyprianou.Ch05
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) P)
    (hmonoX : ∀ᵐ w ∂P, Monotone (fun t => X t w))
    (hmonoY : ∀ᵐ w ∂P, Monotone (fun t => Y t w))
    (hstat : ∀ (s t : NNReal) (a b : ℝ), 0 < a → 0 < b → ∀ u : ℝ,
      charFun ((P.map (fun w => (X (s+t) w-X s w,Y (s+t) w-Y s w))).map
        (fun z => a*z.1+b*z.2)) u =
      charFun ((P.map (fun w => (X t w,Y t w))).map (fun z => a*z.1+b*z.2)) u) :
    ∀ s t : NNReal, P.map (fun w => (X (s+t) w-X s w,Y (s+t) w-Y s w)) =
      P.map (fun w => (X t w,Y t w)) := by
  intro s t
  let I := fun w => (X (s+t) w-X s w,Y (s+t) w-Y s w)
  let J := fun w => (X t w,Y t w)
  have hI : AEMeasurable I P := ((hX (s+t)).sub (hX s)).prodMk ((hY (s+t)).sub (hY s))
  have hJ : AEMeasurable J P := (hX t).prodMk (hY t)
  letI : IsProbabilityMeasure (P.map I) := Measure.isProbabilityMeasure_map hI
  letI : IsProbabilityMeasure (P.map J) := Measure.isProbabilityMeasure_map hJ
  change P.map I = P.map J
  apply bivariateLawEqOfProjectionCharV1
  · rw [ae_map_iff hI]
    filter_upwards [hmonoX,hmonoY] with w hx hy
    exact ⟨sub_nonneg.mpr (hx (by simp)),sub_nonneg.mpr (hy (by simp))⟩
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  · exact hstat s t

