-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_cartan_of_coeff_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:39.865336+00:00
-- url     : https://prove2.me/submissions/1d788eb6-0a9b-4d3e-8616-93d102a4bd6e

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_3c.hex_58.Thm_GroundTheory_Automorphic_GodementJacquet_exists_bound_of_coeff_ne_zero
import Theorems.hex_06.hex_ca.Thm_GroundTheory_Automorphic_Parabolic_exists_eq_mul_diagPow_mul_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (hc : IsCuspidal σ) (w : W)
    {ℓ : Module.Dual ℂ W} (hℓ : ℓ ∈ smoothVectors (Representation.dual σ)) :
    ∃ N : ℕ, ∀ m : levi F n β, ℓ (σ m w) ≠ 0 →
      ∃ (μ c : Fin n → ℤ) (k₁ k₂ : GL (Fin n) F), k₁ ∈ levi F n β ⊓ integralGL F n ∧
        k₂ ∈ levi F n β ⊓ integralGL F n ∧ (m : GL (Fin n) F) = k₁ * Cartan.diagPow F n μ * k₂ ∧
        (∀ i j, β i = β j → c i = c j) ∧ ∀ i, c i ≤ μ i ∧ μ i ≤ c i + N := by
  obtain ⟨N, hN⟩ := exists_bound_of_coeff_ne_zero hσ hc w hℓ
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨μ, k₁, hk₁, k₂, hk₂, hmk⟩ := exists_eq_mul_diagPow_mul_levi m.2
  have hm' : m = ⟨k₁, hk₁.1⟩ * ⟨Cartan.diagPow F n μ, diagPow_mem_levi μ⟩ * ⟨k₂, hk₂.1⟩ :=
    Subtype.ext hmk
  rw [hm'] at hm
  obtain ⟨c, hc1, hc2⟩ := hN μ ⟨k₁, hk₁.1⟩ ⟨k₂, hk₂.1⟩ hk₁.2 hk₂.2 hm
  exact ⟨μ, c, k₁, k₂, hk₁, hk₂, hmk, hc1, hc2⟩
end GroundTheory.Automorphic.GodementJacquet
