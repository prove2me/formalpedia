-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.Unif.exists_P6_comp_le_mul_seminorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:21.505705+00:00
-- url     : https://prove2.me/submissions/a8c7ddaf-c62e-4d2c-99b1-3e194bb119c8

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Theorems.hex_cb.hex_eb.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_sup_le_pS
import Theorems.hex_a0.hex_62.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_continuous_P6
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif
namespace GlobalTheory.CompanionTheory.GodementFE.Unif
theorem _root_.solution (T : Sp →L[ℝ] Sp) :
    ∃ (N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ f : Sp, P6 (T f) ≤ D * pS N f := by
  let q : Seminorm ℝ Sp := P6.comp T.toLinearMap
  have hq : Continuous q := continuous_P6.comp T.continuous
  obtain ⟨u, C, -, hle⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Fin 2 → ℂ) ℂ) q hq
  refine ⟨u.sup fun i => max i.1 i.2, C, C.2, fun f => ?_⟩
  have h1 : q f ≤ (C : ℝ) * (u.sup (schwartzSeminormFamily ℝ (Fin 2 → ℂ) ℂ)) f := hle f
  refine h1.trans (mul_le_mul_of_nonneg_left (sup_le_pS u (fun i hi => ?_) f) C.2)
  have := Finset.le_sup (f := fun i : ℕ × ℕ => max i.1 i.2) hi
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
end GlobalTheory.CompanionTheory.GodementFE.Unif
