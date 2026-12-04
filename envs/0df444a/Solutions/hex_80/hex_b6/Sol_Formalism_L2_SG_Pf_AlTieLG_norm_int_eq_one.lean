-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.norm_int_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:37:53.81638+00:00
-- url     : https://prove2.me/submissions/9dff9fc1-7650-4eb5-9ec8-38056cb3a977

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_e0.hex_b9.Thm_Formalism_L2_SG_Pf_AlTieLG_norm_int_lt_one
import Theorems.hex_94.hex_c7.Thm_Formalism_L2_SG_Pf_AlTieLG_norm_int_le_one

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
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.AlTieLG
theorem _root_.solution (x : 𝓞 F) (hx : x ∉ v.asIdeal) : ‖iotaR v x‖ = 1 :=
  le_antisymm (norm_int_le_one v x) (not_lt.1 fun h => hx ((norm_int_lt_one v x).1 h))
end Formalism.L2.SG.Pf.AlTieLG
