-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwasawaBound.exists_adelicNorm_vecMul_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:55:19.762933+00:00
-- url     : https://prove2.me/submissions/ad5f74e2-d867-454d-89ca-42f51843ed8d

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
import Theorems.hex_99.hex_8c.Thm_GroundTheory_Automorphic_AutomorphicForm_finite_mulSupport_locHeight_finAt
import Theorems.hex_a5.hex_75.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_pos
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_apply_le_locHeight
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_99.hex_97.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_le_of_local
import Theorems.hex_03.hex_b1.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_nonneg
import Theorems.hex_ac.hex_c4.Thm_GroundTheory_Automorphic_Reduction_euclidNorm_vecMul_le
import Theorems.hex_17.hex_c4.Thm_GroundTheory_Automorphic_Reduction_finComp_vecMul_GL
import Theorems.hex_a6.hex_a5.Thm_GroundTheory_Automorphic_Reduction_infComp_vecMul_GL
import Theorems.hex_d5.hex_52.Thm_GroundTheory_Automorphic_Reduction_norm_vecMul_le_of_norm_le
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaBound
open Matrix GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
namespace GlobalTheory.CompanionTheory.IwasawaBound
theorem _root_.solution (h : G2) : ∃ C : ℝ, 1 ≤ C ∧ ∀ y : Fin 2 → 𝔸[ℚ],
    HasFiniteContent y → adelicNorm (y ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])) ≤ C * adelicNorm y := by
  have hb1 : ∀ v, v ∉ (finite_mulSupport_locHeight_finAt h).toFinset →
      locHeight (finAt v h) = 1 := fun v hv => by
    by_contra hne
    exact hv ((finite_mulSupport_locHeight_finAt h).mem_toFinset.2 hne)
  refine ⟨max 1 ((∏ w : InfinitePlace ℚ, (√((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * locHeight (infAt w h))) ^ w.mult) *
    ∏ v ∈ (finite_mulSupport_locHeight_finAt h).toFinset, locHeight (finAt v h)),
    le_max_left _ _, fun y hy => ?_⟩
  have hinf : ∀ w, euclidNorm (infComp w (y ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]))) ≤
      √((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * locHeight (infAt w h)) * euclidNorm (infComp w y) := fun w => by
    rw [infComp_vecMul_GL]
    exact euclidNorm_vecMul_le (locHeight_pos _).le (fun i j => norm_apply_le_locHeight _ i j) _
  have hfin : ∀ v, ‖finComp v (y ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]))‖ ≤
      locHeight (finAt v h) * ‖finComp v y‖ := fun v => by
    rw [finComp_vecMul_GL]
    exact norm_vecMul_le_of_norm_le v (locHeight_pos _).le
      (fun i j => norm_apply_le_locHeight _ i j) _
  have key := adelicNorm_le_of_local (hy.vecMul h) hy
    (fun w => √((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * locHeight (infAt w h)))
    (fun v => locHeight (finAt v h)) (finite_mulSupport_locHeight_finAt h).toFinset hinf hb1 hfin
  exact key.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (adelicNorm_nonneg _))
end GlobalTheory.CompanionTheory.IwasawaBound
