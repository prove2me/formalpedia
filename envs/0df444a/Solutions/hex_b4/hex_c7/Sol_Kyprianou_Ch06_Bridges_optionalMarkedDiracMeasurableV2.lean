-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.optionalMarkedDiracMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:05:53.094285+00:00
-- url     : https://prove2.me/submissions/95138f6d-53d2-49da-85f9-7a550a97ee6a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A measurable optional excursion mark and measurable label define a
measurable measure-valued map, with the missing mark mapped to zero. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (s : Omega → NNReal) (hs : Measurable s)
    (m : Omega → Option ExcursionMarkV2) (hm : Measurable m)
    (B : Set Omega) [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    Measurable (fun w => if w ∈ B then
      match m w with
      | some z => Measure.dirac (s w,z)
      | none => (0 : Measure (NNReal × ExcursionMarkV2))
      else 0) := by
  classical
  unfold instMeasurableOptionExcursionV2 at hm
  have henc := measurable_comap_iff.mp hm
  let e := MeasurableEquiv.prodSumDistrib NNReal ExcursionMarkV2 Unit
  let A : (NNReal × ExcursionMarkV2) ⊕ (NNReal × Unit) →
      Measure (NNReal × ExcursionMarkV2) :=
    Sum.elim Measure.dirac (fun _ => 0)
  have hA : Measurable A := measurable_fun_sum Measure.measurable_dirac measurable_const
  have hmap := hA.comp (e.measurable.comp (hs.prodMk henc))
  apply Measurable.ite hB _ measurable_const
  convert hmap using 1
  funext w
  cases h : m w <;> simp [Function.comp_apply,h,e,A] <;> rfl
