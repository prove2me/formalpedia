-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.integrated_eq_smul_archOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:42:48.719191+00:00
-- url     : https://prove2.me/submissions/c9869a4d-4033-4480-89ef-95be2e2fbdcf

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Theorems.hex_34.hex_5f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archOp_eq_integral
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_61.hex_87.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archRepT_apply
import Theorems.hex_ec.hex_42.Thm_GroundTheory_Automorphic_CuspidalSpectrum_inner_integrated_ccToL1_eq
import Theorems.hex_1e.hex_13.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_smul_archRepT
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {U : Subgroup (AdelicGLn.integralFiniteGL K n)}
    {κ : archGroup K n → ℂ} (hκ : (isExpLieAlgebra K n).IsTestFunction κ)
    {F₀ : CompactlySupportedContinuousMap (normOneGL K n) ℂ} {c : ℝ}
    (hint : ∀ Θ : normOneGL K n → ℂ, Continuous Θ → (∀ u ∈ U, ∀ x, Θ (x * finOne K n u) = Θ x) →
      ∫ x, F₀ x * Θ x ∂μ = c * ∫ a, κ a * Θ (archP K n a) ∂ν)
    {y : CuspL2 μ} (hy : y ∈ fixU μ U) :
    (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ F₀) y = (c : ℂ) • archOp μ ν hκ y := by
  refine ext_inner_left ℂ fun w => ?_
  rw [inner_integrated_ccToL1_eq (cuspRepT μ) μ F₀ w y,
    hint (fun x => ⟪w, cuspRepT μ x y⟫_ℂ) (continuous_const.inner ((cuspRepT μ).continuous_orbit y))
      (fun u hu x => by rw [UnitaryRep.map_mul_apply, hy u hu]),
    inner_smul_right, archOp_eq_integral,
    ← integral_inner (integrable_smul_archRepT μ ν (hκ.continuous _) hκ.2 y)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  show κ a * _ = ⟪w, κ a • archRepT μ a y⟫_ℂ
  rw [inner_smul_right, archRepT_apply]
end GroundTheory.Automorphic.CuspidalSpectrum
