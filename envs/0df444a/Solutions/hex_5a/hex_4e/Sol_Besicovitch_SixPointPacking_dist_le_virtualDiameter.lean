-- Prove2me | solution 1 for Besicovitch.SixPointPacking.dist_le_virtualDiameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:51:35.657371+00:00
-- url     : https://prove2.me/submissions/037513cd-e0e3-4c49-b3a7-0515a10c31b6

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
theorem _root_.solution (i j : packing.support) :
    dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
      packing.virtualDiameter := by
  calc
    _ ≤ _ + (packing.radius i : ℝ) := le_add_of_nonneg_right (packing.radius i).property.1
    _ ≤ _ + (packing.radius j : ℝ) := le_add_of_nonneg_right (packing.radius j).property.1
    _ ≤ _ := packing.pair_le_virtualDiameter i j
end Besicovitch.SixPointPacking
