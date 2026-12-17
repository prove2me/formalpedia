-- Prove2me | solution 1 for Sublemma.MO.mo_456701
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:06:39.769317+00:00
-- url     : https://prove2.me/submissions/5608046a-ecda-44cd-ae72-bbdaf21e7778

import Mathlib
import Definitions.hex_15.hex_69.Def_Sublemma_Rem_mo_456701

set_option autoImplicit false

open Problem

theorem solution : ∀ ℓ ∈ Finset.Icc 1 2, ∀ m ∈ Finset.range 13,
    (B (ℓ + 2 * m + 2) ℓ : ℚ) / (B (ℓ + 2 * m) ℓ : ℚ) = ((ℓ : ℚ) + 2 * m) ^ 2 := by
  decide +kernel
