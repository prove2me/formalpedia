-- Prove2me | solution 1 for Besicovitch.SixPointPacking.isOpen_ballUnionAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:54:11.425763+00:00
-- url     : https://prove2.me/submissions/d5d11bff-e64b-45ae-a247-9eb0c4194438

module
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_b3.hex_42.Def_Besicovitch_SixPoint_Realization
public import Theorems.hex_de.hex_af.Thm_Besicovitch_isOpen_finiteBallUnion


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {normalized physical : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking normalized)
    (physical : SixPointConfiguration E) (scale : ℝ) :
    IsOpen (packing.ballUnionAt physical scale) :=
  isOpen_finiteBallUnion _ _
end Besicovitch.SixPointPacking
