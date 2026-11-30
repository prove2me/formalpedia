-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.inv_mul_mem_integralGL_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:54:56.854802+00:00
-- url     : https://prove2.me/submissions/9830bdba-bee7-4169-8694-735c9938f8eb

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_cf.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvMulMemIntegralGLOfMem
import Theorems.hex_2a.hex_ad.Thm_GlobalTheory_CompanionTheory_SatakeBound_torusPow_central
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_31.hex_7f.Thm_GroundTheory_Automorphic_Iwasawa_coe_torusPow
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_ec.hex_8d.Thm_GroundTheory_Automorphic_Spherical_mem_integralGL_of_forall_mem
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra PositivityTheory.JacquetShalikaLocal
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
namespace GlobalTheory.CompanionTheory.SatakeBound
theorem _root_.solution {x : GL (Fin n) F} (hx : x ∈ minusculeSet F n n) :
    (torusPow F n (fun _ => 1))⁻¹ * x ∈ integralGL F n := by
  obtain ⟨-, h2, h3⟩ := hx
  have hπ : π ≠ 0 := Cartan.uniformizer_ne_zero F
  have hdet : (x : Matrix (Fin n) (Fin n) F).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
  set ϖ := torusPow F n (fun _ => (1 : ℤ)) with hϖ
  have hk : ϖ * x⁻¹ ∈ integralGL F n := by
    refine mem_integralGL_of_forall_mem (fun i j => ?_) ?_
    · have : (ϖ * x⁻¹ : GL (Fin n) F) i j = π * (x⁻¹ : GL (Fin n) F) i j := by
        change ((ϖ : Matrix (Fin n) (Fin n) F) * ((x⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) i j = _
        rw [hϖ, coe_torusPow, diagonal_mul]
        simp
      rw [this]
      exact h2 i j
    · have e : (((ϖ * x⁻¹ : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F).det *
          (x : Matrix (Fin n) (Fin n) F).det = π ^ n := by
        rw [← det_mul, ← Units.val_mul, inv_mul_cancel_right, hϖ, coe_torusPow, det_diagonal]
        simp
      have e' := congrArg (valuation F) e
      rw [map_mul, map_pow, h3] at e'
      have hv : valuation F π ^ n ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hπ)
      exact mul_right_cancel₀ hv (by rw [e', one_mul])
  have := (integralGL F n).inv_mem hk
  rw [_root_.mul_inv_rev, inv_inv] at this
  rwa [show ϖ⁻¹ * x = x * ϖ⁻¹ by
    have hc := torusPow_central (ϖ⁻¹) x ⟨π⁻¹, by
      rw [show ϖ⁻¹ = torusPow F n (fun _ => (-1 : ℤ)) by rw [hϖ, ← torusPow_neg]; congr 1, coe_torusPow]
      simp⟩
    exact hc]
end GlobalTheory.CompanionTheory.SatakeBound
