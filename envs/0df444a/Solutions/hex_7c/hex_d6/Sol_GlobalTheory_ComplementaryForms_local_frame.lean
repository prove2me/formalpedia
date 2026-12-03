-- Prove2me | solution 1 for GlobalTheory.ComplementaryForms.local_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:46:41.903259+00:00
-- url     : https://prove2.me/submissions/87997f77-2335-44b7-8cd5-87ab100065ce

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTraceDualLocalizationIffForallRegularFormStatement
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfForallHeightOneLocalizationIntegrallyClosedStatement
import Definitions.hex_08.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalKaehlerDBasisSmoothSubalgebraStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosurePropertiesStatement
import Definitions.hex_05.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryModuleEqTopFormsOfFiniteCover
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.ComplementaryForms
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
namespace GlobalTheory.ComplementaryForms
theorem _root_.solution (k K : Type) [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) (d : ℕ)
    (τ : DR k K →ₗ[K] K) (w : Fin d → Ω[K⁄k]) (hw : τ (ExteriorAlgebra.ιMulti K d w) = 1)
    (f : B) (u' : Fin d → B) (b : Module.Basis (Fin d) K Ω[K⁄k]) (hb : ∀ j, b j = D k K (u' j : K))
    (hc : ∀ (v : B) (j : Fin d), ∃ c : B, (f : K) * b.repr (D k K (v : K)) j = c) :
    τ (ExteriorAlgebra.ιMulti K d (fun j => D k K (u' j : K))) ≠ 0 ∧
    ∀ y ∈ omB k K B d, ∃ c : B,
      (f : K) ^ d * τ y = τ (ExteriorAlgebra.ιMulti K d (fun j => D k K (u' j : K))) * c := by
  classical
  let φ : Ω[K⁄k] [⋀^Fin d]→ₗ[K] K := τ.compAlternatingMap (ExteriorAlgebra.ιMulti K d)
  have hφ : ∀ v, τ (ExteriorAlgebra.ιMulti K d v) = φ v := fun v => rfl
  have hb' : (⇑b) = fun j => D k K (u' j : K) := funext hb
  have key : ∀ v, φ v = τ (ExteriorAlgebra.ιMulti K d (fun j => D k K (u' j : K))) * b.det v := by
    intro v
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det b φ]
    rw [AlternatingMap.smul_apply, smul_eq_mul, hφ, hb']
  set g := τ (ExteriorAlgebra.ιMulti K d (fun j => D k K (u' j : K))) with hg
  refine ⟨fun h0 => ?_, fun y hy => ?_⟩
  · have := key w
    rw [← hφ, hw, h0, zero_mul] at this
    exact one_ne_zero this
  have hdet : ∀ v : Fin d → K, (∀ j, v j ∈ B) →
      ∃ c : B, (f : K) ^ d * b.det (fun j => D k K (v j)) = c := by
    intro v hv
    choose M hM using fun i j => hc ⟨v j, hv j⟩ i
    refine ⟨(Matrix.of M).det, ?_⟩
    have hs := Matrix.det_smul (b.toMatrix fun j => D k K (v j)) (f : K)
    rw [Fintype.card_fin] at hs
    rw [Module.Basis.det_apply, ← hs]
    have : (f : K) • b.toMatrix (fun j => D k K (v j)) = (algebraMap B K).mapMatrix (Matrix.of M) := by
      ext i j
      simp only [Matrix.smul_apply, Module.Basis.toMatrix_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.of_apply]
      exact hM i j
    rw [this, ← RingHom.map_det]
    rfl
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c₀, hc₀, v, hv, rfl⟩ := hx
    obtain ⟨c, hc'⟩ := hdet v hv
    refine ⟨⟨c₀, hc₀⟩ * c, ?_⟩
    rw [map_smul, smul_eq_mul, hφ, key]
    push_cast
    rw [← hc']
    ring
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, h₁⟩ := hx
    obtain ⟨c₂, h₂⟩ := hy
    exact ⟨c₁ + c₂, by rw [map_add, mul_add, h₁, h₂]; push_cast; ring⟩
  | smul a x _ hx =>
    obtain ⟨c, h⟩ := hx
    refine ⟨algebraMap k B a * c, ?_⟩
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm, h]
    push_cast
    rw [IsScalarTower.algebraMap_apply k B K]
    ring
end GlobalTheory.ComplementaryForms
