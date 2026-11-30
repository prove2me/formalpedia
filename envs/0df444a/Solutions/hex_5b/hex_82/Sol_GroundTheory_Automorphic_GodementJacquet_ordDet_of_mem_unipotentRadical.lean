-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.ordDet_of_mem_unipotentRadical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:59:55.24516+00:00
-- url     : https://prove2.me/submissions/530e8c04-7f97-4aab-af52-876ada09a748

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_21.hex_e0.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_eq_sum_blockOrd
import Theorems.hex_db.hex_bf.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_of_mem_unipotentRadical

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
theorem _root_.solution {γ : Fin n → ℕ} {u : levi F n β}
    (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n γ) : ordDet (u : GL (Fin n) F) = 0 := by
  rw [ordDet_eq_sum_blockOrd]
  exact Finset.sum_eq_zero fun b _ => blockOrd_of_mem_unipotentRadical b hu
end GroundTheory.Automorphic.GodementJacquet
