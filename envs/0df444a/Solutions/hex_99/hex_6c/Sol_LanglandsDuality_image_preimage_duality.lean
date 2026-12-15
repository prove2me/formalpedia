-- Prove2me | solution 1 for LanglandsDuality.image_preimage_duality
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:01:18.886936+00:00
-- url     : https://prove2.me/submissions/b0342645-fc4b-4aaf-a110-9f3b818d3b89

import Mathlib
import Definitions.hex_c5.hex_6f.Def_LanglandsDuality_Framework
open LanglandsDuality
theorem solution {α β : Type} (f : α → β) :
    GaloisConnection (Set.image f) (Set.preimage f) := by
  intro s t
  exact Set.image_subset_iff

