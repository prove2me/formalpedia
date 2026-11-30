-- Prove2me | solution 1 for GlobalTheory.identityComponentOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:31.754365+00:00
-- url     : https://prove2.me/submissions/4af62713-7d7c-4b8b-a069-d5b8939ead8e

import Mathlib
import Definitions.hex_6c.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IdentityComponentOpen_d12b41cbe53351ef
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdentityComponentsSmoothGroupSchemeMulMemStatement
import Definitions.hex_3f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemConnectedComponentInFibreStatement
import Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupSchemeOfIsOpenStableStatement
import Definitions.hex_a1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIdentityComponentsSmoothGroupSchemeStatement
import Definitions.hex_c7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMemIdentityComponents
import Theorems.hex_57.hex_ae.Thm_GlobalTheory_unit_mem_identityComponents
import Theorems.hex_b5.hex_b1.Thm_GlobalTheory_T_exists_openSubgroupScheme_of_isOpen_stable
import Theorems.hex_0d.hex_35.Thm_GlobalTheory_T_identityComponents_smooth_groupScheme_mul_mem
import Theorems.hex_63.hex_da.Thm_GlobalTheory_T_inv_mem_identity_component_fibre
import Theorems.hex_98.hex_0f.Thm_GlobalTheory_T_isOpen_identityComponents_smooth_groupScheme


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace TensorProduct
open scoped CategoryTheory.Obj
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.IdentityComponentOpen := by
  intro S G _ hG
  obtain ⟨G₀, i, j, h1, h2, h3⟩ := GlobalTheory.T.exists_openSubgroupScheme_of_isOpen_stable S G
    {x : G.left | x ∈ connectedComponentIn (G.hom ⁻¹' {G.hom x}) ((η[G]).left (G.hom x))}
    (GlobalTheory.T.isOpen_identityComponents_smooth_groupScheme S G hG) (unit_mem_identityComponents S G) (GlobalTheory.T.identityComponents_smooth_groupScheme_mul_mem S G hG) (GlobalTheory.T.inv_mem_identity_component_fibre S G)
  refine ⟨G₀, i, j, h1, h2, fun x => ?_⟩
  rw [h3]
  rfl
end GlobalTheory
