-- Prove2me | solution 1 for Besicovitch.weightedPairScore_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:55:24.900544+00:00
-- url     : https://prove2.me/submissions/a420df1b-731b-4bce-bcfb-9b76a9c70fad

module
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution (e : E) (c lambda mu : ℝ) (p₁ p₂ w₁ w₂ : E) :
    weightedPairScore e c lambda mu p₁ p₂ w₁ w₂ =
      weightedPairScore e c lambda mu w₁ w₂ p₁ p₂ := by
  simp only [weightedPairScore]
  rw [show ‖e - p₁ - w₁‖ = ‖e - w₁ - p₁‖ by
      congr 1
      abel,
    show ‖e - p₂ - w₂‖ = ‖e - w₂ - p₂‖ by
      congr 1
      abel]
  ring
end Besicovitch
