-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.inverseClockTranslationAtAttainedLevelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:03:10.782551+00:00
-- url     : https://prove2.me/submissions/5cfa050c-ce19-44ed-85a8-5a52fb4d8352

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- At a finite attained clock level, strict inverse times at later levels
translate exactly under chronological shift and subtraction of the clock value. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s u : NNReal) (hm : Monotone (fun t => L t w))
    (hT : L T w = s) :
    excursionInverseClockV2 L (s+u) w =
      (T : WithTop NNReal) + excursionInverseClockV2
        (fun t z => L (T+t) z - L T z) u w := by
  let A : Set (WithTop NNReal) := (fun t : NNReal => (t : WithTop NNReal)) ''
    {t : NNReal | s+u < L t w}
  let B : Set (WithTop NNReal) := (fun t : NNReal => (t : WithTop NNReal)) ''
    {t : NNReal | u < L (T+t) w - L T w}
  have he : A = (fun b : WithTop NNReal => (T : WithTop NNReal)+b) '' B := by
    ext a
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hle : T ≤ t := by
        by_contra! hn
        exact (not_lt_of_ge (show L t w ≤ s+u from (hm hn.le).trans
          (by change L T w ≤ s+u; rw [hT]; exact le_self_add))) ht
      refine ⟨((t-T : NNReal) : WithTop NNReal),⟨t-T,?_,rfl⟩,?_⟩
      · change u < L (T+(t-T)) w-L T w
        rw [add_comm T,tsub_add_cancel_of_le hle,hT]
        exact lt_tsub_iff_right.mpr (by simpa [add_comm] using ht)
      · change (T : WithTop NNReal)+((t-T : NNReal) : WithTop NNReal) = (t : WithTop NNReal)
        rw [← WithTop.coe_add,add_comm T,tsub_add_cancel_of_le hle]
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      refine ⟨T+t,?_,WithTop.coe_add _ _⟩
      change u < L (T+t) w - L T w at ht
      rw [hT] at ht
      simpa [add_comm] using (lt_tsub_iff_right.mp ht)
  change sInf A = (T : WithTop NNReal)+sInf B
  rw [he]
  apply le_antisymm
  · by_cases hB : B.Nonempty
    · obtain ⟨b,hb⟩ := hB
      obtain ⟨v,hv,rfl⟩ := hb
      have hfin : sInf ((fun b : WithTop NNReal => (T : WithTop NNReal)+b) '' B) ≠ ⊤ :=
        ne_top_of_le_ne_top ((show ((T+v : NNReal) : WithTop NNReal) ≠ ⊤ from WithTop.coe_ne_top))
          (by simpa only [WithTop.coe_add] using
            (sInf_le (show (T : WithTop NNReal)+(v : WithTop NNReal) ∈
              (fun b : WithTop NNReal => (T : WithTop NNReal)+b) '' B from
              ⟨v,⟨v,hv,rfl⟩,rfl⟩)))
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hTr : T ≤ r := by
        apply WithTop.coe_le_coe.mp
        rw [hr]
        apply le_sInf
        rintro _ ⟨b,hb,rfl⟩
        exact le_self_add
      have hbound : ((r-T : NNReal) : WithTop NNReal) ≤ sInf B := by
        apply le_sInf
        rintro _ ⟨t,ht,rfl⟩
        apply WithTop.coe_le_coe.mpr
        apply tsub_le_iff_right.mpr
        apply WithTop.coe_le_coe.mp
        rw [hr,WithTop.coe_add]
        exact sInf_le ⟨t,⟨t,ht,rfl⟩,by rw [add_comm]⟩
      calc
        _ = (r : WithTop NNReal) := hr.symm
        _ = (T : WithTop NNReal)+((r-T : NNReal) : WithTop NNReal) := by
          rw [← WithTop.coe_add,add_comm T,tsub_add_cancel_of_le hTr]
        _ ≤ _ := add_le_add_right hbound _
    · rw [Set.not_nonempty_iff_eq_empty.mp hB,Set.image_empty,sInf_empty,WithTop.add_top]
  · apply le_sInf
    rintro _ ⟨b,hb,rfl⟩
    exact add_le_add_right (sInf_le hb) _
