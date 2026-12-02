-- Prove2me | solution 1 for Besicovitch.SixPointPacking.sum_radiusAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:48.154409+00:00
-- url     : https://prove2.me/submissions/4b05026c-7054-48f5-9171-b2fb07b1cd73

module
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_b3.hex_42.Def_Besicovitch_SixPoint_Realization
public import Theorems.hex_8b.hex_9e.Thm_Besicovitch_finiteBallUnion_nonempty
public import Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
attribute [local simp] Besicovitch.finiteBallUnion_nonempty
attribute [local simp] Besicovitch.mem_finiteBallUnion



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
theorem _root_.solution (packing : SixPointPacking normalized) (scale : ℝ) :
    (∑ i ∈ packing.support.attach, scale * (packing.radius i : ℝ)) =
      scale * packing.totalRadius := by
  simp [totalRadius, Finset.mul_sum]
end Besicovitch.SixPointPacking
