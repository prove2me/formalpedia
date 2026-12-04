-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.uniqLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:06:55.908763+00:00
-- url     : https://prove2.me/submissions/c87d7fa5-c8cd-43f4-b70b-58a2d5feff79

import Definitions.hex_ab.hex_d8.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_UniqLat
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_8f.hex_24.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_WeierstrassPEventuallyEq
import Definitions.hex_09.hex_2d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_WeierstrassPEventuallyEqNhdsNEOfZero
import Definitions.hex_4e.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_LatOfDiscrHolds
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_UniqInvHolds
import Theorems.hex_f2.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_uniqLat_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
theorem _root_.solution : UniqLat := by
  unfold UniqLat
  intro Λ Λ' hΛ hΛ' h2 h3
  exact uniqLat_holds Λ Λ' hΛ hΛ' h2 h3
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
