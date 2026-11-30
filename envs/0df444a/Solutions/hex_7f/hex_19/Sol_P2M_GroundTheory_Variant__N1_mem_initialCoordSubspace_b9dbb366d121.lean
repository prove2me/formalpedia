-- Prove2me | solution 1 for P2M_GroundTheory_Variant__N1_mem_initialCoordSubspace_b9dbb366d121
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:41:53.144687+00:00
-- url     : https://prove2.me/submissions/fd68dd72-045c-4752-a2bf-552425141c98

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1
namespace GroundTheory.Variant₂.N1
theorem _root_.solution {K : Type*} [Field K] {n k : ℕ} (v : Fin n → K) :
    v ∈ (initialCoordSubspace k : Submodule K (Fin n → K)) ↔ ∀ i : Fin n, k ≤ (i : ℕ) → v i = 0 :=
  Iff.rfl
end GroundTheory.Variant₂.N1
