-- Prove2me | solution 1 for Besicovitch.finiteBallUnion_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:35.340591+00:00
-- url     : https://prove2.me/submissions/c3801bba-39d0-4f5f-b336-e786e8fa8ab4

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
attribute [local simp] Besicovitch.mem_finiteBallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset ι} {center : support → X}
    {radius : support → ℝ} :
    (finiteBallUnion support center radius).Nonempty ↔ ∃ i : support, 0 < radius i := by
  simp [finiteBallUnion]
end Besicovitch
