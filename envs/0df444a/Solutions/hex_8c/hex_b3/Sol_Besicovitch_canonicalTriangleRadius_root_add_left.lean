-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_root_add_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:12.755745+00:00
-- url     : https://prove2.me/submissions/3d29ca3a-e2c5-4801-9e46-141698629830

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
    canonicalTriangleRadius root left right .root +
      canonicalTriangleRadius root left right .left = dist root left := by
  simp only [canonicalTriangleRadius]
  ring
end Besicovitch
