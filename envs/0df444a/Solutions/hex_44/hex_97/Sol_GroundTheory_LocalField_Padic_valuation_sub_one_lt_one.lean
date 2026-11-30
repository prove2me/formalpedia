-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.valuation_sub_one_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:17:39.210893+00:00
-- url     : https://prove2.me/submissions/d36a4be8-418b-425c-8ec5-22a851303aac

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_80.hex_02.Thm_GroundTheory_LocalField_FormalGroup_valuation_algebraMap_lt_one_of_irreducible
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
omit [TopologicalSpace Ω] [IsValuativeTopology Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution {n : ℕ} {ζ : Ω} (hζ : ζ ^ (p ^ n) = 1) :
    valuation Ω (ζ - 1) < 1 := by
  have hp1 : valuation Ω (p : Ω) < 1 := by
    have h := valuation_algebraMap_lt_one_of_irreducible (L := Ω) (irreducible_natCast_integer p)
    simpa using h
  induction n generalizing ζ with
  | zero =>
    rw [pow_zero, pow_one] at hζ
    simp [hζ]
  | succ n ih =>
    have h1 : (ζ ^ p) ^ (p ^ n) = 1 := by rw [← pow_mul, ← pow_succ']; exact hζ
    have ih' := ih h1
    by_contra hge
    replace hge := not_lt.1 hge
    have hv1 : valuation Ω ζ = 1 := by
      have hN : valuation Ω ζ ^ (p ^ (n + 1)) = 1 := by rw [← map_pow, hζ, map_one]
      have hN0 : p ^ (n + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
      rcases lt_trichotomy (valuation Ω ζ) 1 with h | h | h
      · exact absurd hN (pow_lt_one₀ zero_le h hN0).ne
      · exact h
      · exact absurd hN (one_lt_pow₀ h hN0).ne'
    have hle : valuation Ω (ζ - 1) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (by simp [hv1])
    have heq : valuation Ω (ζ - 1) = 1 := le_antisymm hle hge
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out
      (⟨ζ - 1, (Valuation.mem_integer_iff _ _).2 hle⟩ : 𝒪[Ω]) 1
    have e : ζ ^ p - 1 = (ζ - 1) ^ p + (p : Ω) * (ζ - 1) * (r : Ω) := by
      have := congrArg Subtype.val hr
      simp only [Subring.coe_pow, Subring.coe_add, Subring.coe_mul, Subring.coe_one,
        Subring.coe_natCast, one_pow, mul_one, sub_add_cancel] at this
      rw [this]
      ring
    have hr1 : valuation Ω (r : Ω) ≤ 1 := (Valuation.mem_integer_iff _ _).1 r.2
    have hlt : valuation Ω ((p : Ω) * (ζ - 1) * (r : Ω)) < valuation Ω ((ζ - 1) ^ p) := by
      rw [map_pow, heq, one_pow, map_mul, map_mul, heq, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hr1) hp1
    have : valuation Ω (ζ ^ p - 1) = 1 := by
      rw [e, (valuation Ω).map_add_eq_of_lt_left hlt, map_pow, heq, one_pow]
    exact absurd ih' (by rw [this]; exact lt_irrefl 1)
end GroundTheory.LocalField.Padic
