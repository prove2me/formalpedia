-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.X_inv_mul_mem_zetaIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:27.29127+00:00
-- url     : https://prove2.me/submissions/520ade9f-aa08-4fa1-bbf9-35c7cd542396

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Theorems.hex_ef.hex_34.Thm_GroundTheory_Automorphic_GodementJacquet_exists_eval_mul
import Theorems.hex_65.hex_c1.Thm_GroundTheory_Automorphic_GodementJacquet_qs_add
import Theorems.hex_00.hex_26.Thm_GroundTheory_Automorphic_GodementJacquet_mem_zetaSet_of_translate
import Theorems.hex_ba.hex_d9.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_diagPow_single
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_60.hex_62.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_eq_qs_zpow
import Theorems.hex_41.hex_05.Thm_GroundTheory_Automorphic_GodementJacquet_eval_div_algebraMap
import Theorems.hex_6a.hex_54.Thm_GroundTheory_Automorphic_GodementJacquet_exists_re_of_norm_qs_lt
import Theorems.hex_41.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_mul
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero n] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    {R : RatFunc ℂ} (hR : R ∈ zetaIdeal π μ) : RatFunc.X⁻¹ * R ∈ zetaIdeal π μ := by
  set c : ℂ := qs F (((n : ℂ) - 1) / 2) with hcdef
  have hc : c ≠ 0 := qs_ne_zero _
  refine Submodule.span_induction (p := fun R _ => RatFunc.X⁻¹ * R ∈ zetaIdeal π μ) ?_ ?_ ?_ ?_ hR
  · intro R hR
    set a := Cartan.diagPow F n (Pi.single 0 1)
    have hXinv : ∀ x : ℂ, x ≠ 0 → (RatFunc.X⁻¹ : RatFunc ℂ).eval (RingHom.id ℂ) x = x⁻¹ := by
      intro x hx
      have := eval_div_algebraMap 1 X (x := x) (by simpa using hx)
      rw [map_one, RatFunc.algebraMap_X, one_div] at this
      rw [this]
      simp
    have hmem : RatFunc.C c⁻¹ * RatFunc.X⁻¹ * R ∈ zetaSet π μ := by
      refine mem_zetaSet_of_translate μ hR a⁻¹ ?_
      obtain ⟨ε, hε, hεR⟩ := exists_eval_mul (RatFunc.C c⁻¹ * RatFunc.X⁻¹) R
      obtain ⟨ε', hε', hεR'⟩ := exists_eval_mul (RatFunc.C c⁻¹) (RatFunc.X⁻¹ : RatFunc ℂ)
      obtain ⟨s₁, hs₁⟩ := exists_re_of_norm_qs_lt (F := F) (lt_min hε hε')
      refine ⟨s₁, fun s hs => ?_⟩
      have hsm := hs₁ s hs
      have hinv : ordDet a⁻¹ = -1 := by
        have h1 := ordDet_mul a⁻¹ a
        rw [inv_mul_cancel, ordDet_diagPow_single] at h1
        have h0 : ordDet (1 : GL (Fin n) F) = 0 := by simp [ordDet, LocalField.ord_one]
        omega
      rw [hεR _ (qs_ne_zero s) (hsm.trans_le (min_le_left _ _)),
        hεR' _ (qs_ne_zero s) (hsm.trans_le (min_le_right _ _)), RatFunc.eval_C,
        hXinv _ (qs_ne_zero s), detPow_eq_qs_zpow, hinv, qs_add, ← hcdef]
      simp only [RingHom.id_apply, _root_.zpow_neg, zpow_one, mul_inv]
      ring
    have : RatFunc.X⁻¹ * R = c • (RatFunc.C c⁻¹ * RatFunc.X⁻¹ * R) := by
      rw [Algebra.smul_def, RatFunc.algebraMap_eq_C, ← mul_assoc, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact add_mem hx hy
  · intro c' x _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx
end GroundTheory.Automorphic.GodementJacquet
