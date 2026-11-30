-- Prove2me | solution 1 for Annulus.inner_decomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:22.039367+00:00
-- url     : https://prove2.me/submissions/a66f9f0f-9666-4429-afa5-fb60e22362e4

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {n : Plane} (hn : ‖n‖ = 1) (x q : Plane) :
    inner ℝ x q = inner ℝ x n * inner ℝ n q + inner ℝ x (J n) * inner ℝ (J n) q := by
  conv_lhs => rw [decomp_frame hn x]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
end Annulus
