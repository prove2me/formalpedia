-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_ordDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:26.307157+00:00
-- url     : https://prove2.me/submissions/e766a94e-878e-4c59-8fc5-d37ea7e757ee

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_8c.hex_93.Thm_GroundTheory_Automorphic_GodementJacquet_isOpen_leviIntegral
import Theorems.hex_f8.hex_e3.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_of_forall_mul
import Theorems.hex_41.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_mul
import Theorems.hex_19.hex_4b.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_of_mem_integralGL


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
theorem _root_.solution :
    IsLocallyConstant fun m : levi F n β => ordDet (m : GL (Fin n) F) :=
  isLocallyConstant_of_forall_mul fun m => ⟨leviIntegral F n β, isOpen_leviIntegral, fun k hk => by
    show ordDet (((m * k : levi F n β) : GL (Fin n) F)) = _
    rw [Subgroup.coe_mul, ordDet_mul, ordDet_of_mem_integralGL (Subgroup.mem_subgroupOf.1 hk), add_zero]⟩
end GroundTheory.Automorphic.GodementJacquet
