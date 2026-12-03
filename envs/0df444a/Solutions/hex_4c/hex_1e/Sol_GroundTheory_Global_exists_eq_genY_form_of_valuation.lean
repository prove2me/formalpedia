-- Prove2me | solution 1 for GroundTheory.Global.exists_eq_genY_form_of_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:14:08.87876+00:00
-- url     : https://prove2.me/submissions/68d44c95-06a0-43fc-97e5-6f7d9a429e19

import Mathlib
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_7a.hex_1c.Def_GroundTheory_GlobalFields_ComplexMultiplication_IsogenyDegreeOne
import Theorems.hex_bf.hex_cd.Thm_GroundTheory_Global_exists_algebraMap_eq_of_valuationPoint_le_one
import Theorems.hex_22.hex_95.Thm_GroundTheory_Arith_Abelian_algebraMap_C_functionField
import Theorems.hex_b8.hex_cd.Thm_GroundTheory_Arith_Abelian_algebraMap_smul_basis
import Theorems.hex_f7.hex_e9.Thm_GroundTheory_Arith_Abelian_genX_eq
import Theorems.hex_62.hex_28.Thm_GroundTheory_Arith_Abelian_natDegree_norm_smul_basis_of_ne_zero
import Theorems.hex_09.hex_71.Thm_GroundTheory_Arith_Abelian_natDegree_norm_smul_basis_of_p_eq_zero
import Theorems.hex_e3.hex_2a.Thm_GroundTheory_Arith_Abelian_natDegree_norm_smul_basis_of_q_eq_zero
import Theorems.hex_0c.hex_77.Thm_GroundTheory_Arith_Abelian_valuationInfty_algebraMap
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_77.hex_e4.Thm_GroundTheory_Global_variableChangePoint_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.variableChangePoint_zero



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {W : WeierstrassCurve F}
  [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution {g : W.toAffine.FunctionField}
    (h : ∀ P : W.toAffine.Point, P ≠ 0 → valuationPoint W P g ≤ 1)
    (h0 : valuationInfty W g = exp 3) :
    ∃ γ δ ε : F, γ ≠ 0 ∧ g = algebraMap F W.toAffine.FunctionField γ * genY W +
      algebraMap F W.toAffine.FunctionField δ * genX W + algebraMap F W.toAffine.FunctionField ε := by
  obtain ⟨p, q, rfl⟩ := exists_algebraMap_eq_of_valuationPoint_le_one h
  have ha : p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial X ≠ 0 := by
    intro h'
    rw [h', map_zero, map_zero] at h0
    exact exp_ne_zero h0.symm
  rw [valuationInfty_algebraMap, valuationInftyCoord_apply W ha, exp_inj] at h0
  by_cases hq : q = 0
  · subst hq
    rw [natDegree_norm_smul_basis_of_q_eq_zero] at h0
    omega
  have hdeg : q.natDegree = 0 ∧ p.natDegree ≤ 1 := by
    by_cases hp : p = 0
    · subst hp
      rw [natDegree_norm_smul_basis_of_p_eq_zero hq] at h0
      exact ⟨by omega, by simp⟩
    · rw [natDegree_norm_smul_basis_of_ne_zero hp hq] at h0
      have h1 := le_max_left (2 * p.natDegree) (2 * q.natDegree + 3)
      have h2 := le_max_right (2 * p.natDegree) (2 * q.natDegree + 3)
      omega
  obtain ⟨c, rfl⟩ : ∃ c : F, q = C c := ⟨_, eq_C_of_natDegree_eq_zero hdeg.1⟩
  obtain ⟨c₁, c₀, rfl⟩ : ∃ c₁ c₀ : F, p = C c₁ * X + C c₀ :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one hdeg.2⟩
  refine ⟨c, c₁, c₀, ?_, ?_⟩
  · rintro rfl
    exact hq (map_zero C)
  · rw [algebraMap_smul_basis]
    simp only [map_add, map_mul, algebraMap_C_functionField, ← genX_eq]
    ring
end GroundTheory.Global
