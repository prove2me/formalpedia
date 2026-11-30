-- Prove2me | solution 1 for HsVirial.hardSpherePairCoordinateEquiv_preimage_flatProductBallRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:15.065017+00:00
-- url     : https://prove2.me/submissions/adbe484c-1cd9-4b6f-b9aa-a29999b01b3e

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_25.hex_06.Thm_HsVirial_hardSpherePairCoordinate_block_zero
import Theorems.hex_a0.hex_5b.Thm_HsVirial_hardSpherePairCoordinate_block_one

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    hardSpherePairCoordinateEquiv ⁻¹'
        hardSphereFlatProductBallRegion 2 =
      ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1 := by
  ext p
  change (∀ i, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (fun a => hardSpherePairCoordinateEquiv p (i, a)) ∈
        ball (0 : HSPosition 3) 1) ↔
    p.1 ∈ ball (0 : HSPosition 3) 1 ∧ p.2 ∈ ball (0 : HSPosition 3) 1
  constructor
  · intro hp
    have h0 := hp (0 : Fin 2)
    have h1 := hp (1 : Fin 2)
    rw [hardSpherePairCoordinate_block_zero] at h0
    rw [hardSpherePairCoordinate_block_one] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · change (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSpherePairCoordinateEquiv p (0, a)) ∈
          ball (0 : HSPosition 3) 1
      rw [hardSpherePairCoordinate_block_zero]
      exact h0
    · change (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSpherePairCoordinateEquiv p (1, a)) ∈
          ball (0 : HSPosition 3) 1
      rw [hardSpherePairCoordinate_block_one]
      exact h1
end HsVirial
