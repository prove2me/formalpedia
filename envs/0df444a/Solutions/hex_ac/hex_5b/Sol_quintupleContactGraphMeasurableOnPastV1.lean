-- Prove2me | solution 1 for quintupleContactGraphMeasurableOnPastV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:55:46.327646+00:00
-- url     : https://prove2.me/submissions/3cf440c0-6b80-4c1c-8ae7-7dccb111822f

import Theorems.hex_fc.hex_dc.Thm_MeasureTheory_StronglyAdapted_isStronglyProgressive_of_rightContinuous
import Theorems.hex_e2.hex_a7.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_debut_lt
import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
open Set MeasureTheory
open scoped NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (Y M : NNReal → Ω → ℝ)
    (hY : IsStronglyProgressive F Y) (hM : IsStronglyProgressive F M) (t : NNReal) :
    @MeasurableSet (NNReal × Ω) (.prod inferInstance (F t))
      ({q : NNReal × Ω | Y q.1 q.2 = M q.1 q.2} ∩ (Iic t ×ˢ univ)) := by
  letI n : MeasurableSpace Ω := F t
  let i : Iic t × Ω → NNReal × Ω := Prod.map Subtype.val id
  have hi : MeasurableEmbedding i :=
    (MeasurableEmbedding.subtype_coe measurableSet_Iic).prodMap MeasurableEmbedding.id
  let S : Set (Iic t × Ω) := {q | Y q.1 q.2 = M q.1 q.2}
  have hs : MeasurableSet S := measurableSet_eq_fun (hY t).measurable (hM t).measurable
  have he :
      {q : NNReal × Ω | Y q.1 q.2 = M q.1 q.2} ∩ (Iic t ×ˢ univ) = i '' S := by
    ext q
    constructor
    · intro h
      exact ⟨(⟨q.1,h.2.1⟩,q.2),h.1,by cases q; rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq,q.1.property,mem_univ _⟩
  rw [he]
  exact hi.measurableSet_image.mpr hs

