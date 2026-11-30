-- Prove2me | solution 1 for TunnellMap.orthogonalFrameExec_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:15:33.530722+00:00
-- url     : https://prove2.me/submissions/8174e49b-60f9-40ce-8fda-a32e7b719fce

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Theorems.hex_ee.hex_5a.Thm_TunnellMap_frame_linearIndependent

set_option autoImplicit true
open TunnellMap
variable {p : Triple}
namespace TunnellMap
theorem _root_.solution (hp : tripleGCD p = 1) {a b : ℤ}
    (h : span2 a b (frameE₁ p) (frameE₂ p) = ⟨0, 0, 0⟩) : a = 0 ∧ b = 0 :=
  frame_linearIndependent (orthogonalFrameExec p hp) h
end TunnellMap
