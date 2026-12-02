-- Prove2me | solution 1 for Besicovitch.weightedPairScore_le_smul_second_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:55:50.767761+00:00
-- url     : https://prove2.me/submissions/d7611fb1-993e-44bd-9ed1-e54f2c13ca43

module
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Theorems.hex_e5.hex_25.Thm_Besicovitch_weightedPairScore_le_smul_second_left
public import Theorems.hex_44.hex_37.Thm_Besicovitch_weightedPairScore_swap

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution (e : E) (c lambda mu : ℝ)
    (p₁ p₂ w₁ w₂ : E) {a : ℝ} (ha_zero : 0 ≤ a) (ha_one : a ≤ 1)
    (hmu : 0 ≤ mu) (hpenalty : 2 + mu ≤ weightedSecondPenalty c lambda mu) :
    weightedPairScore e c lambda mu p₁ p₂ w₁ w₂ ≤
      weightedPairScore e c lambda mu p₁ p₂ w₁ (a • w₂) := by
  rw [weightedPairScore_swap e c lambda mu p₁ p₂ w₁ w₂,
    weightedPairScore_swap e c lambda mu p₁ p₂ w₁ (a • w₂)]
  exact weightedPairScore_le_smul_second_left e c lambda mu w₁ w₂ p₁ p₂
    ha_zero ha_one hmu hpenalty
end Besicovitch
