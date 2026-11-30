-- Prove2me | solution 1 for TunnellMap.frame_same_lattice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:15:41.28153+00:00
-- url     : https://prove2.me/submissions/3a194c97-5142-438a-8fbb-056281f4a67f

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Theorems.hex_a6.hex_d3.Thm_TunnellMap_frame_span_iff

set_option autoImplicit true
open TunnellMap
variable {p : Triple} (F G : OrthogonalFrame p)
namespace TunnellMap
theorem _root_.solution (r : Triple) :
    (∃ a b : ℤ, r = span2 a b F.e₁ F.e₂) ↔ (∃ a b : ℤ, r = span2 a b G.e₁ G.e₂) := by
  rw [frame_span_iff F r, frame_span_iff G r]
end TunnellMap
