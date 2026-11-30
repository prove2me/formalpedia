-- Prove2me | solution 1 for TunnellMap.orthogonalFrameExec_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:15:41.768134+00:00
-- url     : https://prove2.me/submissions/8eb9ade6-76ea-478e-8d63-7d51beab9856

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Theorems.hex_a6.hex_d3.Thm_TunnellMap_frame_span_iff

set_option autoImplicit true
open TunnellMap
variable {p : Triple}
namespace TunnellMap
theorem _root_.solution (hp : tripleGCD p = 1) (r : Triple) :
    (∃ a b : ℤ, r = span2 a b (frameE₁ p) (frameE₂ p)) ↔ dot p r = 0 :=
  frame_span_iff (orthogonalFrameExec p hp) r
end TunnellMap
