-- Prove2me | solution 1 for GlobalTheory.SiegTwo.Th_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:29.95601+00:00
-- url     : https://prove2.me/submissions/29080d5e-4df3-411b-8f44-7d5710000cd7

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_54.hex_70.Thm_GlobalTheory_SiegTwo_gP_eq_one_sub_mul_gP
import Theorems.hex_8c.hex_f1.Thm_GlobalTheory_SiegTwo_gS_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
theorem _root_.solution {q t : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ht0 : t ≠ 0) (ht : t ≠ 1) :
    Th q (q * t) = -t⁻¹ * Th q t ∧ E q (q * t) = E q t - 1 := by
  have e : q * (q * t)⁻¹ = t⁻¹ := by field_simp
  have h1 : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  have h2 : t - 1 ≠ 0 := sub_ne_zero.2 ht
  constructor
  · rw [Th, Th, gP_eq_one_sub_mul_gP hq t, gP_eq_one_sub_mul_gP hq (q * t)⁻¹, e]
    field_simp
    ring
  · rw [E, E, gS_step hq t, gS_step hq (q * t)⁻¹, e]
    have : t⁻¹ / (1 - t⁻¹) = -(t / (1 - t)) - 1 := by field_simp; ring
    rw [this]; ring
end GlobalTheory.SiegTwo
