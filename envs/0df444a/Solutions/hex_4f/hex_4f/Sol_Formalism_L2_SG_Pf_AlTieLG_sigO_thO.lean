-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.sigO_thO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:17:39.271628+00:00
-- url     : https://prove2.me/submissions/fe969ffe-5689-4a7a-b17b-0871fa73a57f

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_51.hex_71.Thm_Formalism_MainNotions_LocalModelPeriodLattices_conjF_eq_complexConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieLG
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
  Formalism.L2.SG.Pf.AlTieEta Filter Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (p : PlF D) {θ : D.host.E} {c tr nm : 𝓞 D.host.F}
variable {p}
namespace Formalism.L2.SG.Pf.AlTieLG
theorem _root_.solution (h : ThetaAt p θ c tr nm) : ((sigO (thO h) : 𝓞 D.host.E) : D.host.E) = D.conjF θ := by
  rw [Formalism.MainNotions.LocalModelPeriodLattices.conjF_eq_complexConj]
  rfl
end Formalism.L2.SG.Pf.AlTieLG
