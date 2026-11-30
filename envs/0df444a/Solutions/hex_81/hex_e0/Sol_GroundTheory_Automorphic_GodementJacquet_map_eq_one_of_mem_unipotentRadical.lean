-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.map_eq_one_of_mem_unipotentRadical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:23.272877+00:00
-- url     : https://prove2.me/submissions/a2df6b66-135b-459c-a297-c9a3f08cd3db

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_ed.hex_26.Thm_GroundTheory_Automorphic_GodementJacquet_exists_conj_mem_leviIntegral
import Theorems.hex_ec.hex_da.Thm_GroundTheory_Automorphic_GodementJacquet_eq_one_of_mem_leviIntegral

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
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (θ : levi F n β →* NNReal) (hθ : Continuous θ)
    {γ : Fin n → ℕ} {u : levi F n β} (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n γ) :
    θ u = 1 := by
  obtain ⟨t, ht⟩ := exists_conj_mem_leviIntegral hu
  have h := eq_one_of_mem_leviIntegral θ hθ ht
  have ht0 : θ t ≠ 0 := by
    intro h0
    have : θ t * θ t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  rw [map_mul, map_mul, map_inv, mul_comm (θ t), mul_assoc, mul_inv_cancel₀ ht0, mul_one] at h
  exact h
end GroundTheory.Automorphic.GodementJacquet
