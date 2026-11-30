-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_eq_zero_of_cuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:18:56.525283+00:00
-- url     : https://prove2.me/submissions/1b281643-102e-4f76-8254-ec34b2368af9

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_f4.hex_2c.Thm_GroundTheory_Automorphic_GodementJacquet_map_mul_right_eq_self_of_mem_unipotentRadical
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_31.hex_22.Thm_GroundTheory_Automorphic_Parabolic_exists_finset_of_isCuspidal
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hc : IsCuspidal σ) (μ : Measure (levi F n β))
    [μ.IsHaarMeasure] {i₀ j₀ : Fin n} (hij : β i₀ = β j₀) (hne : i₀ ≠ j₀)
    (ℓ : Module.Dual ℂ W) {G : levi F n β → ℂ}
    (hG : ∀ m u : levi F n β, (u : GL (Fin n) F) ∈ unipotentRadical F n (splitFun {i₀}) →
      G (m * u) = G m)
    (hint : ∀ w' : W, Integrable (fun m => G m * ℓ (σ m w')) μ) (w : W) :
    ∫ m, G m * ℓ (σ m w) ∂μ = 0 := by
  let L : W →ₗ[ℂ] ℂ :=
    { toFun := fun w' => ∫ m, G m * ℓ (σ m w') ∂μ
      map_add' := fun x y => by
        rw [← integral_add (hint x) (hint y)]
        congr 1
        funext m
        rw [map_add, map_add, mul_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1
        funext m
        rw [map_smul, map_smul, smul_eq_mul]
        ring }
  have hinv : ∀ u : levi F n β, (u : GL (Fin n) F) ∈ unipotentRadical F n (splitFun {i₀}) →
      ∀ x : W, L (σ u x - x) = 0 := by
    intro u hu x
    rw [map_sub, sub_eq_zero]
    show ∫ m, G m * ℓ (σ m (σ u x)) ∂μ = ∫ m, G m * ℓ (σ m x) ∂μ
    have e := map_mul_right_eq_self_of_mem_unipotentRadical μ hu
    have hfun : (fun m => G m * ℓ (σ m (σ u x))) = fun m => (fun m => G m * ℓ (σ m x)) (m * u) := by
      funext m
      show _ = G (m * u) * ℓ (σ (m * u) x)
      rw [hG m u hu, map_mul, Module.End.mul_apply]
    rw [hfun]
    have hmeas : AEMeasurable (· * u : levi F n β → levi F n β) μ :=
      (measurable_mul_const u).aemeasurable
    have h2 := integral_map hmeas (f := fun m => G m * ℓ (σ m x)) (by rw [e]; exact (hint x).1)
    rw [e] at h2
    exact h2.symm
  obtain ⟨U, hU, hwU⟩ := exists_finset_of_isCuspidal hc (S := {i₀})
    ⟨i₀, j₀, hij, Finset.mem_singleton_self _, by simpa using hne.symm⟩ w
  have hle : Submodule.span ℂ {y | ∃ u ∈ U, ∃ x, y = σ u x - x} ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, x, rfl⟩
    exact hinv u (hU u hu) x
  exact hle hwU
end GroundTheory.Automorphic.GodementJacquet
