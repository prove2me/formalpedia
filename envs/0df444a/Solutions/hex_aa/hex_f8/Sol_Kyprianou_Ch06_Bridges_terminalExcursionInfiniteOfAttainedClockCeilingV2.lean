-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.terminalExcursionInfiniteOfAttainedClockCeilingV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:03:23.703133+00:00
-- url     : https://prove2.me/submissions/4f612088-f08c-4893-9062-8acfee471db4

import Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An attained finite ceiling with valid indexed data gives an infinite terminal mark. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T : NNReal)
    (hmax : ∀ t : NNReal, L t w ≤ L T w)
    (hv : ∀ s z, indexedExcursionDataV2 X L s w = some z → ValidExcursionMarkV2 z) :
    ∃ m : ExcursionMarkV2, terminalExcursionV2 X L w = some m ∧
      excursionLifetimeV2 m = ⊤ := by
  let k := L T w
  have hk : totalLocalTimeV2 L w = (k : WithTop NNReal) := by
    unfold totalLocalTimeV2
    exact le_antisymm (iSup_le fun t => by exact_mod_cast hmax t)
      (le_iSup (fun t : NNReal => (L t w : WithTop NNReal)) T)
  have hb : excursionInverseClockV2 L k w = ⊤ := by
    unfold excursionInverseClockV2
    have he : {t : NNReal | k < L t w} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht => (not_lt_of_ge (hmax t)) ht
    rw [he, Set.image_empty, sInf_empty]
  have ha : excursionInverseClockLeftV2 L k w ≤ (T : WithTop NNReal) := by
    unfold excursionInverseClockLeftV2
    split
    · exact zero_le
    · apply sSup_le
      rintro _ ⟨u, hu, rfl⟩
      exact sInf_le ⟨T, hu, rfl⟩
  have hab : excursionInverseClockLeftV2 L k w < excursionInverseClockV2 L k w := by
    rw [hb]
    exact lt_of_le_of_lt ha (WithTop.coe_lt_top T)
  have hdata : ∃ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L k w = some z ∧ z.2.1 = ⊤ := by
    unfold indexedExcursionDataV2
    dsimp only
    rw [if_pos hab]
    simp only [hb, if_true]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨z, hz, hzlife⟩ := hdata
  obtain ⟨m, hm, hidx⟩ := Bridges.liftValidIndexedExcursionV2 X L k w z hz (hv k z hz)
  refine ⟨m, ?_, ?_⟩
  · unfold terminalExcursionV2
    simp only [hk, WithTop.coe_ne_top, if_false, WithTop.untopD_coe]
    exact hidx
  · unfold excursionLifetimeV2
    rw [hm, hzlife]
