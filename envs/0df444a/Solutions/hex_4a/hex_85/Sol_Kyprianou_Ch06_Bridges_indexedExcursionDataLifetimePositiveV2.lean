-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.indexedExcursionDataLifetimePositiveV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:05:28.457342+00:00
-- url     : https://prove2.me/submissions/874e2342-0e62-4f3c-8712-cd358f6da082

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Every indexed datum has positive lifetime before checking the other mark axioms. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (z : ExcursionMarkDataV2)
    (hz : indexedExcursionDataV2 X L s w = some z) :
    (0 : WithTop NNReal) < z.2.1 := by
  unfold indexedExcursionDataV2 at hz
  dsimp only at hz
  split at hz
  next hab =>
    injection hz with he
    rw [← he]
    dsimp only
    split
    · exact WithTop.top_pos
    next h =>
      have ha : excursionInverseClockLeftV2 L s w ≠ ⊤ :=
        ne_of_lt (lt_of_lt_of_le hab le_top)
      have hh : (excursionInverseClockLeftV2 L s w).untopD 0 <
          (excursionInverseClockV2 L s w).untopD 0 := by
        obtain ⟨a, ha'⟩ := WithTop.ne_top_iff_exists.mp ha
        obtain ⟨b, hb'⟩ := WithTop.ne_top_iff_exists.mp h
        rw [← ha', ← hb'] at hab ⊢
        simpa only [WithTop.untopD_coe, WithTop.coe_lt_coe] using hab
      exact_mod_cast (tsub_pos_of_lt hh)
  next => contradiction
