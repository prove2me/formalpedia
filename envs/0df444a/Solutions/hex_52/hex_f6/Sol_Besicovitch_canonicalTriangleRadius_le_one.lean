-- Prove2me | solution 1 for Besicovitch.canonicalTriangleRadius_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:51.604693+00:00
-- url     : https://prove2.me/submissions/acf9178c-364d-40cd-821f-152e3e3386ed

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Theorems.hex_c1.hex_4b.Thm_Besicovitch_canonicalTriangleRadius_root_le_average
public import Theorems.hex_a0.hex_cb.Thm_Besicovitch_canonicalTriangleRadius_left_le_dist
public import Theorems.hex_8f.hex_d6.Thm_Besicovitch_canonicalTriangleRadius_right_le_dist

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution (root left right : X)
    (hleft : dist root left ≤ 1) (hright : dist root right ≤ 1) (label : SixPointLabel) :
    canonicalTriangleRadius root left right label ≤ 1 := by
  cases label
  · exact (canonicalTriangleRadius_root_le_average root left right).trans (by linarith)
  · exact (canonicalTriangleRadius_left_le_dist root left right).trans hleft
  · exact (canonicalTriangleRadius_right_le_dist root left right).trans hright
end Besicovitch
