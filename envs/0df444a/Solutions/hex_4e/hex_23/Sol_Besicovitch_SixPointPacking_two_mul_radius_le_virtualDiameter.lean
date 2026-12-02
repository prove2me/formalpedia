-- Prove2me | solution 1 for Besicovitch.SixPointPacking.two_mul_radius_le_virtualDiameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:51:43.190149+00:00
-- url     : https://prove2.me/submissions/89f431ef-b671-45a2-b481-bb492d569a65

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Mathlib.Data.Finset.Lattice.Fold
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)
namespace Besicovitch.SixPointPacking
theorem _root_.solution (i : packing.support) :
    2 * (packing.radius i : ℝ) ≤ packing.virtualDiameter := by
  simpa [two_mul] using packing.pair_le_virtualDiameter i i
end Besicovitch.SixPointPacking
