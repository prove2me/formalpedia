-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.aeval_derivative_ltPoly_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:09.492875+00:00
-- url     : https://prove2.me/submissions/cd22503b-8caf-4874-a012-f854b13b72cb

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_68.hex_6f.Thm_GroundTheory_LocalField_FormalGroup_valuation_algebraMap_integer_le_one
import Theorems.hex_a8.hex_57.Thm_GroundTheory_LocalField_FormalGroup_aeval_derivative_ltPoly
import Theorems.hex_64.hex_16.Thm_GroundTheory_LocalField_FormalGroup_exists_card_residueField_eq
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hπ : Irreducible π) {z : L} (hz : valuation L z < 1) :
    aeval z (derivative ((ltPoly π).map (algebraMap 𝒪[K] K))) ≠ 0 := by
  have hq := one_lt_card_residueField' K
  obtain ⟨c, hc⟩ := exists_card_residueField_eq hπ
  have hcL : (Nat.card 𝓀[K] : L) = algebraMap K L (π : K) * algebraMap K L (c : K) := by
    rw [← map_mul, ← Subring.coe_mul, ← hc]
    simp
  rw [aeval_derivative_ltPoly, hcL, mul_assoc, ← mul_one_add]
  refine mul_ne_zero ?_ ?_
  · rw [ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
    exact fun h => hπ.ne_zero (Subtype.ext h)
  · refine (Valuation.ne_zero_iff (valuation L)).mp ?_
    rw [Valuation.map_one_add_of_lt]
    · exact one_ne_zero
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_algebraMap_integer_le_one c))
        (pow_lt_one₀ zero_le hz (by omega))
end GroundTheory.LocalField.FormalGroup
