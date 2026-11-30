-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.leftInverseClockLowerBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:05:27.918634+00:00
-- url     : https://prove2.me/submissions/9f9f2978-74d4-45a0-95a2-4bd042461ed3

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Strictly after the left inverse, a nondecreasing clock is at least the indexed level. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (s t : NNReal) (hm : Monotone (fun u => L u w))
    (ha : excursionInverseClockLeftV2 L s w < (t : WithTop NNReal)) :
    s ≤ L t w := by
  by_contra! h
  obtain ⟨u, hu, hus⟩ := exists_between h
  have hs : s ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hleft : excursionInverseClockV2 L u w ≤ excursionInverseClockLeftV2 L s w := by
    unfold excursionInverseClockLeftV2
    rw [if_neg hs]
    exact le_sSup ⟨u, hus, rfl⟩
  have hright : (t : WithTop NNReal) ≤ excursionInverseClockV2 L u w := by
    unfold excursionInverseClockV2
    apply le_sInf
    rintro _ ⟨v, hv, rfl⟩
    change (t : WithTop NNReal) ≤ (v : WithTop NNReal)
    exact_mod_cast (le_of_not_gt (fun ht => (not_lt_of_ge ((hm ht.le).trans hu.le)) hv))
  exact (not_lt_of_ge (hright.trans hleft)) ha
