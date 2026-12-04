-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.prod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:25:24.977179+00:00
-- url     : https://prove2.me/submissions/1271cb68-cbe4-495d-872e-651a8eb81fd1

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
theorem _root_.solution (h : ThetaAt p θ c tr nm) (b : 𝓞 D.host.F) :
    (thO h - algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b) * (sigO (thO h) - algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b) =
      algebraMap (𝓞 D.host.F) (𝓞 D.host.E) (b ^ 2 - tr * b + nm) := by
  apply RingOfIntegers.coe_injective
  have hb : ∀ z : 𝓞 D.host.F,
      ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) z : 𝓞 D.host.E) : D.host.E) = ((z : D.host.F) : D.host.E) :=
    fun z => rfl
  push_cast [hb, sigO_thO h]
  rw [h.htr, h.hnm]
  show (θ - _) * (D.conjF θ - _) = _
  ring
end Formalism.L2.SG.Pf.AlTieLG
