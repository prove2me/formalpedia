-- Prove2me | solution 1 for Besicovitch.SixPointPacking.transport_totalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:05.53019+00:00
-- url     : https://prove2.me/submissions/f2a41e4b-1bdf-43da-8cd9-cd3830fa41df

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration configuration' : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2)) :
    (packing.transport hdistance).totalRadius = packing.totalRadius := rfl
end Besicovitch.SixPointPacking
