-- Prove2me | solution 1 for GlobalTheory.ThZero.first_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:30.136869+00:00
-- url     : https://prove2.me/submissions/c4c3b2e6-36ca-46ef-84d7-801693710272

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_69.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelEqZeroIffLattice
import Theorems.hex_54.hex_e1.Thm_GlobalTheory_ThZero_ee_add
import Theorems.hex_34.hex_d2.Thm_GlobalTheory_ThZero_ee_ne
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_ThZero_ee_neg
import Theorems.hex_a9.hex_46.Thm_GlobalTheory_ThZero_ee_eq_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.ThZero
namespace GlobalTheory.ThZero
theorem _root_.solution (z : ℂ) : ee (z / 2) - ee (-z / 2) = 0 ↔ ∃ k : ℤ, z = k := by
  rw [← ee_eq_one_iff, sub_eq_zero]
  have h1 : ee z = ee (z / 2) * ee (z / 2) := by rw [← ee_add]; congr 1; ring
  have h2 : ee (-z / 2) = (ee (z / 2))⁻¹ := by rw [← ee_neg]; congr 1; ring
  rw [h1, h2]
  have h3 := ee_ne (z / 2)
  constructor
  · intro h
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ h3
  · intro h
    exact eq_inv_of_mul_eq_one_left h
end GlobalTheory.ThZero
