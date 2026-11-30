-- Prove2me | solution 1 for DeletionCode.BubbleCatalogue.family_extra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:21:57.363002+00:00
-- url     : https://prove2.me/submissions/37f5da1c-9d5e-41d2-9d3e-d7b986a3f0cb

import Definitions.hex_b6.hex_31.Def_DeletionCode_BubbleContextGeometry
import Definitions.hex_5d.hex_eb.Def_DeletionCode_ConnectedBlocks
import Mathlib.Algebra.BigOperators.Pi
import Definitions.hex_94.hex_d2.Def_DeletionCode_BubbleCatalogue
import Theorems.hex_c1.hex_7c.Thm_DeletionCode_BubbleCatalogue_pathWord_length

set_option autoImplicit true
open DeletionCode DeletionCode.BubbleCatalogue
open Windows HeaderRecovery CatalogueWords CatalogueBridge GeneratingModel
open SignedSupport BubbleContextGeometry SpectrumLocalization
open scoped BigOperators
namespace DeletionCode.BubbleCatalogue
theorem _root_.solution {B : Type*} {k : ℕ} (words : B → BubbleWord k) (rank : B → ℕ)
    (b : B) (side : Bool) :
    (editedFamily words rank).family.extra b side =
      (pathWord (words b) side).length - windowLength k := by
  rw [pathWord_length]
  rfl
end DeletionCode.BubbleCatalogue
