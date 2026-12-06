-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mass_le_csInf_lower
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:08:21.579676+00:00
-- url     : https://prove2.me/submissions/0023736d-2174-4bb2-b392-162077f04e0c

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (s : Set Kyprianou.Ch10.Mass) (δ a : Kyprianou.Ch10.Mass),
      s.Nonempty → (∀ b ∈ s, δ ≤ b) → (∀ b ∈ s, a ≤ b) → a ≤ sInf s := by
  intro s δ a hne hδ ha
  exact le_csInf hne ha
