-- Prove2me | solution 1 for Scott1980.Neighborhood.fixMap_rel_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:17.471278+00:00
-- url     : https://prove2.me/submissions/04c12f26-4183-42f8-a330-752d4767b53c

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
import Theorems.hex_06.hex_b5.Thm_Scott1980_Neighborhood_fixElement_mem_iff_chain
import Theorems.hex_6e.hex_7d.Thm_Scott1980_Neighborhood_ApproximableMap_rel_iff_mem_principal
import Theorems.hex_f9.hex_49.Thm_Scott1980_Neighborhood_fixMap_toElementMap


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)
namespace Scott1980.Neighborhood
theorem _root_.solution (gN : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P P (decodeList c))
      : Set (ApproximableMap V V)).Nonempty) (c ℓ : ℕ) :
    (fixMap V).rel (Xenum P P gN c) (P.X ℓ) ↔
      ∃ full : List ℕ,
        gStepsOK (toApproxMap ((funSpace V V).principal (Xenum_mem P P gN hgN c))) P P.masterIdx full
        ∧ P.X (gLastOf P.masterIdx full) ⊆ P.X ℓ := by
  rw [(fixMap V).rel_iff_mem_principal (Xenum_mem P P gN hgN c), fixMap_toElementMap]
  exact fixElement_mem_iff_chain _ P P.masterIdx P.masterIdx_spec ℓ
end Scott1980.Neighborhood
