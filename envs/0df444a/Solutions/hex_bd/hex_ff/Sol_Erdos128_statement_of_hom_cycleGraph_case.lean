-- Prove2me | solution 1 for Erdos128.statement_of_hom_cycleGraph_case
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:52:40.741956+00:00
-- url     : https://prove2.me/submissions/b46853db-e59c-49da-9881-b4ee639ec45c

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup
import Theorems.hex_88.hex_b7.Thm_Erdos128_not_denseOnHalves_of_hom_cycleGraph

open Erdos128
open SimpleGraph Finset
theorem solution :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DenseOnHalves G → IsEmpty (G →g cycleGraph 5) :=
  fun _ _ _ hG => ⟨fun f => not_denseOnHalves_of_hom_cycleGraph f hG⟩
