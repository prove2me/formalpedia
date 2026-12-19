-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archOp_comm_archCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:42:24.04462+00:00
-- url     : https://prove2.me/submissions/b2941a84-398f-4d8d-be25-43bd5f3be40b

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Theorems.hex_34.hex_5f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archOp_eq_integral
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_23.hex_88.Thm_GroundTheory_Automorphic_AutomorphicForm_integral_conj_archGroup
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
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
theorem _root_.solution {κ : archGroup K n → ℂ} (hκ : (isExpLieAlgebra K n).IsTestFunction κ)
    (hconj : ∀ k ∈ archCompact K n, ∀ a, κ (k * a * k⁻¹) = κ a) {k : archGroup K n}
    (hk : k ∈ archCompact K n) (x : CuspL2 μ) :
    archRepT μ k (archOp μ ν hκ x) = archOp μ ν hκ (archRepT μ k x) := by
  rw [archOp_eq_integral, archOp_eq_integral,
    ← (archRepT μ k).integral_comp_comm (integrable_smul_archRepT μ ν (hκ.continuous _) hκ.2 x)]
  have e : ∀ a, archRepT μ k (κ a • archRepT μ a x) =
      (fun b => κ b • archRepT μ b (archRepT μ k x)) (k * a * k⁻¹) := by
    intro a
    show _ = κ (k * a * k⁻¹) • archRepT μ (k * a * k⁻¹) (archRepT μ k x)
    rw [hconj k hk a, map_smul, ← BanachRep.map_mul_apply, ← BanachRep.map_mul_apply]
    congr 3
    group
  simp_rw [e]
  exact integral_conj_archGroup ν (fun b => κ b • archRepT μ b (archRepT μ k x)) k
end GroundTheory.Automorphic.CuspidalSpectrum
