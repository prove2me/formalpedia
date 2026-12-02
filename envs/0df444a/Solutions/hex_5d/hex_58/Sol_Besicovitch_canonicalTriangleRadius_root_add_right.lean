-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_root_add_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:16.682561+00:00
-- url     : https://prove2.me/submissions/3f67ed9c-b37e-4efc-9e72-2ad2e476fadc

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
      canonicalTriangleRadius root left right .right = dist root right := by
  simp only [canonicalTriangleRadius]
  ring
end Besicovitch
