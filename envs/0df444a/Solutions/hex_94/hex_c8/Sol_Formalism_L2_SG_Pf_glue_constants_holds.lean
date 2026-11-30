-- Prove2me | solution 1 for Formalism.L2.SG.Pf.glue_constants_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:17:17.744545+00:00
-- url     : https://prove2.me/submissions/50daa9e5-e7e6-446b-a2ac-6e4e8ffbac82

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_88.hex_0a.Thm_Formalism_L2_SG_Pf_localBoundSecond_of
import Theorems.hex_b6.hex_03.Thm_Formalism_L2_SG_Pf_localBoundFirst_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
namespace Formalism.L2.SG.Pf
theorem _root_.solution (k r : ℕ) : Glue k r := by
  intro F _ _ _ E _ _ _ _ M hOK V _ _ H hrk hk P hR hex hHp R d0 hS
  exact ⟨localBoundFirst_of hOK hk hR.2.2.1 hex hHp hS, localBoundSecond_of hOK hk hR.2.2.1 hex hHp hS _,
    localBoundSecond_of hOK hk hR.2.2.1 hex hHp hS _⟩
end Formalism.L2.SG.Pf
