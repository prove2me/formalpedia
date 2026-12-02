-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_right_le_dist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:26.878819+00:00
-- url     : https://prove2.me/submissions/153501cf-ff10-4878-ade2-c7c70fdc8a89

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
    canonicalTriangleRadius root left right .right ≤ dist root right := by
  simp only [canonicalTriangleRadius]
  have htriangle := dist_triangle right root left
  rw [dist_comm right root, dist_comm right left] at htriangle
  nlinarith
end Besicovitch
