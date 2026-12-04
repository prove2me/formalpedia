-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.quotThrough_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:15:00.282992+00:00
-- url     : https://prove2.me/submissions/e34b46cf-998c-4048-8c0a-8614bcb40964

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_8c.hex_cd.Thm_Formalism_IndefR_CxPass_BlockMetrics_quotMetC_through

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution : QuotThrough := by
  exact fun n m d d' A hA P hP C D hDC hE N hN P' hP' J hJ hPC =>
    quotMetC_through A hA P hP C D hDC hE N hN P' hP' J hJ hPC
end Formalism.IndefR.CxPass.BlockMetrics
