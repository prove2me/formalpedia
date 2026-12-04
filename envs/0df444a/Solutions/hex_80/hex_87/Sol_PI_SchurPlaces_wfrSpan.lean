-- Prove2me | solution 1 for PI.SchurPlaces.wfrSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:08:29.721393+00:00
-- url     : https://prove2.me/submissions/7e62bfdf-4704-4774-a834-2e01b81f49b6

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Theorems.hex_94.hex_0e.Thm_PI_SchurPlaces_frameAt
import Theorems.hex_af.hex_4d.Thm_PI_SchurPlaces_LeviLA_perp_efz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open PI PI.SchurPlaces
open Formalism.L2.SG.KappaOffDiagonal PI.SchurPlaces.LeviLA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace PI.SchurPlaces
theorem _root_.solution : WfrSpan := by
  intro D X u v y hef hz
  exact perp_efz (frameAt X u v) y hef hz
end PI.SchurPlaces
