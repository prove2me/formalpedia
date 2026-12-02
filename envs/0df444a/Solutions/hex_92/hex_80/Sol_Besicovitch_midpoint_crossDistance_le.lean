-- Prove2me | solution 1 for Besicovitch.midpoint_crossDistance_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:18.542741+00:00
-- url     : https://prove2.me/submissions/a94d810a-bf81-48ed-873b-c574cdc5ac6a

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace Besicovitch
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e p w : E) :
    ‖e - p - w‖ ≤ (‖e - (2 : ℝ) • p‖ + ‖e - (2 : ℝ) • w‖) / 2 := by
  have heq : e - p - w =
      (1 / 2 : ℝ) • ((e - (2 : ℝ) • p) + (e - (2 : ℝ) • w)) := by
    module
  calc
    ‖e - p - w‖ = (1 / 2 : ℝ) *
        ‖(e - (2 : ℝ) • p) + (e - (2 : ℝ) • w)‖ := by
      rw [heq, norm_smul]
      norm_num [Real.norm_eq_abs]
    _ ≤ (1 / 2 : ℝ) *
        (‖e - (2 : ℝ) • p‖ + ‖e - (2 : ℝ) • w‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = _ := by ring
end Besicovitch
