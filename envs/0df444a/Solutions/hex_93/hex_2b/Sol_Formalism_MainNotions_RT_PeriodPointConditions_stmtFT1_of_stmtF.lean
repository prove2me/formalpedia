-- Prove2me | solution 1 for Formalism.MainNotions.RT.PeriodPointConditions.stmtFT1_of_stmtF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:41.903378+00:00
-- url     : https://prove2.me/submissions/60040646-ddaa-4a1b-b634-f0b3ae7946b3

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT Formalism.MainNotions.RT.PeriodPointConditions
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [local instance] MemberForms.clsPFin
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.RT.PeriodPointConditions
theorem _root_.solution {𝒪 : LiftErrorLocal.ObjClass} {H : WeightAlgebra.KHyp} {C2h A2 CR CRd C1 C2 C3 CA CD CH : ℝ}
    (h : LiftErrorLocal.KudlaFamilyStatement 𝒪 H C2h A2 CR CRd C1 C2 C3 CA CD Fm CH) : LiftErrorFamilyInClassOfChainIntegrality Fm 𝒪 H C2h A2 CR CRd C1 C2 C3 CA CD CH :=
  fun XF hO _ hA => h XF hO hA
end Formalism.MainNotions.RT.PeriodPointConditions
