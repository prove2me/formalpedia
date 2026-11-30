-- Prove2me | solution 1 for LateralTheory.E.E4.lgi_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:32.19918+00:00
-- url     : https://prove2.me/submissions/1e522a2a-cd28-475f-b580-73b00ebdabeb

import Mathlib
import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution {k L : Type} [Field k] [Field L] [Algebra k L] {S T : Subalgebra k L} (hST : S ≤ T) (x : L)
    (hx : IsIntegral S x) : IsIntegral T x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hST).toRingHom, hm.map _, ?_⟩
  rw [eval₂_map]
  exact hp
end LateralTheory.E.E4
