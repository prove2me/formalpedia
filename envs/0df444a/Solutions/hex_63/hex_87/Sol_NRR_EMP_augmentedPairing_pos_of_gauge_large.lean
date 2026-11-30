-- Prove2me | solution 1 for NRR.EMP.augmentedPairing_pos_of_gauge_large
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:48.674326+00:00
-- url     : https://prove2.me/submissions/2b9897ad-3d9c-40fd-aff9-283202833a7a

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
import Theorems.hex_86.hex_53.Thm_NRR_EMP_augmentedPairing_eq
import Theorems.hex_63.hex_59.Thm_NRR_EMP_max_normalized_weight_nonneg
import Theorems.hex_d6.hex_3d.Thm_NRR_EMP_positiveWeightMass_le_card_mul_max
import Theorems.hex_31.hex_66.Thm_NRR_EMP_WeightNormalized_normalizeWeight
import Theorems.hex_93.hex_18.Thm_NRR_EMP_deviationPairing_lower_bound_of_max
import Theorems.hex_7c.hex_bc.Thm_NRR_EMP_deviationPairing_pos_of_max_gt
import Theorems.hex_4a.hex_a6.Thm_NRR_EMP_powerGapBound_nonneg
import Theorems.hex_f7.hex_59.Thm_NRR_SolidConvexBody_area_pos


set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
open NRR
open NRR.EMP
open Geometry RealInnerProductSpace
variable {n : Nat}
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : WeightE' n)
    (hlarge :
      (n : Real) * (powerGapBound K s + 1) +
          (powerGapBound K s * K.area + 1) <
        weightCoercivityGauge (fun i => w i)) :
    0 < inner Real w (augmentedAreaDeviation K s hn hs w) := by
  let u : Fin n → Real := normalizeWeight fun i => w i
  let m : Real := weightMean fun i => w i
  have hu : WeightNormalized u := WeightNormalized_normalizeWeight _ hn
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ u
    ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩
  have hkmax : ∀ i, u i ≤ u k := fun i => hk i (Finset.mem_univ i)
  have hk0 : 0 ≤ u k := max_normalized_weight_nonneg hn u k hkmax hu
  have hdevLB := deviationPairing_lower_bound_of_max K s hn hs u hu k hkmax
  have hK0 : 0 ≤ K.area := le_of_lt (SolidConvexBody.ofConvexBody K).area_pos
  have hC0 : 0 ≤ powerGapBound K s := powerGapBound_nonneg K s
  have hsplit :
      (n : Real) * (powerGapBound K s + 1) < positiveWeightMass u ∨
      powerGapBound K s * K.area + 1 < |m| := by
    unfold weightCoercivityGauge at hlarge
    exact lt_or_lt_of_add_lt_add hlarge
  rw [augmentedPairing_eq K s hn hs w]
  rcases hsplit with hmass | hmean
  · have hmassUB := positiveWeightMass_le_card_mul_max hn u k hkmax hu
    have hnR : 0 < (n : Real) := Nat.cast_pos.mpr hn
    have hklarge : powerGapBound K s < u k := by
      nlinarith
    have hdevpos := deviationPairing_pos_of_max_gt K s hn hs u hu k hkmax hklarge
    positivity
  · have hmSq : powerGapBound K s * K.area < m ^ 2 := by
      have hB : 0 ≤ powerGapBound K s * K.area := mul_nonneg hC0 hK0
      have habs0 : 0 ≤ |m| := abs_nonneg m
      nlinarith [sq_abs m]
    have hnR : 1 ≤ (n : Real) := by exact_mod_cast hn
    have hdevCoarse : -(powerGapBound K s * K.area) ≤ deviationPairing K s u := by
      calc
        -(powerGapBound K s * K.area) ≤
            (u k - powerGapBound K s) * K.area := by
              nlinarith
        _ ≤ deviationPairing K s u := hdevLB
    nlinarith
end NRR.EMP
