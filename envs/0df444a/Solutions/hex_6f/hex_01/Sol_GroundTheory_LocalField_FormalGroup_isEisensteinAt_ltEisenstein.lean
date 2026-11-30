-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.isEisensteinAt_ltEisenstein
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:25.751032+00:00
-- url     : https://prove2.me/submissions/107608f2-edfb-4889-a00a-0e9144baad2a

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_a3.hex_ea.Thm_GroundTheory_LocalField_FormalGroup_coeff_zero_ltPolyIter
import Theorems.hex_42.hex_33.Thm_GroundTheory_LocalField_FormalGroup_ltEisenstein_monic
import Theorems.hex_07.hex_2f.Thm_GroundTheory_LocalField_FormalGroup_map_residue_ltEisenstein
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
  {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hπ : Irreducible π) (n : ℕ) :
    (ltEisenstein π n).IsEisensteinAt (IsLocalRing.maximalIdeal 𝒪[K]) where
  leading := by
    rw [(ltEisenstein_monic π n).1.leadingCoeff]
    exact fun h => (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top
      ((Ideal.eq_top_iff_one _).mpr h)
  mem {k} hk := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, map_residue_ltEisenstein hπ, coeff_X_pow]
    rw [(ltEisenstein_monic π n).2] at hk
    simp [hk.ne]
  notMem := by
    have hq := one_lt_card_residueField' K
    have h0 : (ltEisenstein π n).coeff 0 = π := by
      rw [ltEisenstein, coeff_add, coeff_C_zero, coeff_zero_eq_eval_zero, eval_pow,
        ← coeff_zero_eq_eval_zero, coeff_zero_ltPolyIter, zero_pow (by omega), add_zero]
    rw [h0, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have : (1 : 𝒪[K]) = π * c := by
      refine mul_left_cancel₀ hπ.ne_zero ?_
      calc π * 1 = π := mul_one π
        _ = π ^ 2 * c := hc
        _ = π * (π * c) := by ring
    exact hπ.not_isUnit (Units.mkOfMulEqOne π c this.symm).isUnit
end GroundTheory.LocalField.FormalGroup
