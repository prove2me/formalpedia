-- Prove2me | solution 1 for Besicovitch.SixPointPacking.ediam_ballUnionAt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:54:12.77597+00:00
-- url     : https://prove2.me/submissions/51a55b70-104f-4f75-8868-914898dcaa52

module
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_b3.hex_42.Def_Besicovitch_SixPoint_Realization
public import Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter
public import Theorems.hex_b3.hex_ad.Thm_Besicovitch_ediam_finiteBallUnion_le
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
theorem _root_.solution (packing : SixPointPacking normalized)
    (physical : SixPointConfiguration E) {scale : ℝ} (hscale : 0 ≤ scale)
    (hdistance : ∀ i j : packing.support,
      dist (physical i.1.1 i.1.2) (physical j.1.1 j.1.2) =
        scale * dist (normalized i.1.1 i.1.2) (normalized j.1.1 j.1.2)) :
    Metric.ediam (packing.ballUnionAt physical scale) ≤
      ENNReal.ofReal (scale * packing.virtualDiameter) := by
  let maximum := packing.support.attach.sup' packing.support_nonempty.attach fun i ↦
    packing.support.attach.sup' packing.support_nonempty.attach fun j ↦
      dist (physical i.1.1 i.1.2) (physical j.1.1 j.1.2) +
        scale * packing.radius i + scale * packing.radius j
  have hmaximum : maximum ≤ scale * packing.virtualDiameter := by
    dsimp only [maximum]
    apply Finset.sup'_le
    intro i hi
    apply Finset.sup'_le
    intro j hj
    rw [hdistance i j]
    calc
      scale * dist (normalized i.1.1 i.1.2) (normalized j.1.1 j.1.2) +
            scale * packing.radius i + scale * packing.radius j =
          scale * (dist (normalized i.1.1 i.1.2) (normalized j.1.1 j.1.2) +
            packing.radius i + packing.radius j) := by ring
      _ ≤ scale * packing.virtualDiameter :=
        mul_le_mul_of_nonneg_left (packing.pair_le_virtualDiameter i j) hscale
  exact (ediam_finiteBallUnion_le packing.support_nonempty _ _).trans
    (ENNReal.ofReal_le_ofReal hmaximum)
end Besicovitch.SixPointPacking
