-- Prove2me | solution 1 for PositivityTheory.ThKR.card_infinitePlace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:11:21.304628+00:00
-- url     : https://prove2.me/submissions/47a165b7-96d5-4671-a747-d330c578ef75

import Mathlib
set_option autoImplicit false
open NumberField

theorem solution {F : Type} [Field F] [NumberField F] [IsTotallyReal F] : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F, add_zero]
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F] at h
  omega
