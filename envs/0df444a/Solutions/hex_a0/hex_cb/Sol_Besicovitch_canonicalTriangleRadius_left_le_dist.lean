-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_left_le_dist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:21.771267+00:00
-- url     : https://prove2.me/submissions/077390d6-62be-4b85-9522-fe2bec2c8530

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution (root left right : X) :
    canonicalTriangleRadius root left right .left ≤ dist root left := by
  simp only [canonicalTriangleRadius]
  have htriangle := dist_triangle left root right
  rw [dist_comm left root] at htriangle
  nlinarith
end Besicovitch
