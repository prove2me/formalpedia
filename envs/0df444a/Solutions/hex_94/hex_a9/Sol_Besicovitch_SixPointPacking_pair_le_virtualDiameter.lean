-- Prove2me | solution 1 for Besicovitch.SixPointPacking.pair_le_virtualDiameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:50:57.392881+00:00
-- url     : https://prove2.me/submissions/2a13eee6-2b87-4fdc-a2dc-f8322916cba7

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Mathlib.Data.Finset.Lattice.Fold
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing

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
    dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
        packing.radius i + packing.radius j ≤ packing.virtualDiameter := by
  unfold virtualDiameter
  calc
    _ ≤ packing.support.attach.sup' packing.support_nonempty.attach (fun j ↦
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
          packing.radius i + packing.radius j) := Finset.le_sup' _ (Finset.mem_attach _ j)
    _ ≤ _ := Finset.le_sup'
      (fun i ↦ packing.support.attach.sup' packing.support_nonempty.attach fun j ↦
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
          packing.radius i + packing.radius j) (Finset.mem_attach _ i)
end Besicovitch.SixPointPacking
