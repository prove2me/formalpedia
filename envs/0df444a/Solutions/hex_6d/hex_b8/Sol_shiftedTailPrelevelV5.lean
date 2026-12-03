-- Prove2me | solution 1 for shiftedTailPrelevelV5
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T22:06:03.946375+00:00
-- url     : https://prove2.me/submissions/9851ea62-fde7-4fdf-8f8e-d4046f8a13e3

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Kyprianou.Ch06 Set
open scoped NNReal
set_option autoImplicit false
set_option linter.unusedVariables false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (hMonotone : Monotone (fun t : NNReal => L t w))
    (hFinite : excursionInverseClockV2 L s w ≠ ⊤) :
    ∀ t : NNReal, t < (excursionInverseClockV2 L s w).untopD 0 →
      L t w ≤ s := by
  intro t ht
  by_contra! h
  have hi : excursionInverseClockV2 L s w ≤ (t : WithTop NNReal) := by
    unfold excursionInverseClockV2
    exact sInf_le ⟨t,h,rfl⟩
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hFinite
  rw [← hu, WithTop.untopD_coe] at ht
  rw [← hu] at hi
  exact (not_lt_of_ge hi) (WithTop.coe_lt_coe.mpr ht)
