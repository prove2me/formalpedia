-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.c_eq_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:58.458497+00:00
-- url     : https://prove2.me/submissions/19ae4db9-3582-4e50-8e14-700e1f5b06f9

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_4f.hex_4f.Thm_Formalism_L2_SG_Pf_AlTieLG_sigO_thO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (h : ThetaAt p θ c tr nm) :
    algebraMap (𝓞 D.host.F) (𝓞 D.host.E) c = (thO h - sigO (thO h)) ^ 2 := by
  apply RingOfIntegers.coe_injective
  have hb : algebraMap (𝓞 D.host.E) D.host.E (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) c) =
      ((c : D.host.F) : D.host.E) := rfl
  rw [hb, h.hc, map_pow, map_sub]
  show _ = ((thO h : D.host.E) - ((sigO (thO h) : 𝓞 D.host.E) : D.host.E)) ^ 2
  rw [sigO_thO h]
  rfl
end Formalism.L2.SG.Pf.AlTieLG
