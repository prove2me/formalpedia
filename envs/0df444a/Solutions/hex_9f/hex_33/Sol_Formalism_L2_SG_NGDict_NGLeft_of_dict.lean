-- Prove2me | solution 1 for Formalism.L2.SG.NGDict.NGLeft_of_dict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:26:12.545731+00:00
-- url     : https://prove2.me/submissions/317b4c80-5a83-4f66-90f3-48bce294e9d5

import Mathlib
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_06.hex_34.Def_Formalism_FlagUnipotentLattices_GlobalAssemblyDoubled
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Theorems.hex_a9.hex_c0.Thm_Formalism_MainNotions_KappaEndpoints_NGOrbit0_of
import Theorems.hex_9c.hex_a5.Thm_Formalism_MainNotions_KappaEndpoints_NGUnimod_of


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGDict
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints
namespace Formalism.L2.SG.NGDict
theorem _root_.solution (k r : ℕ) (hk : 4 * r + 7 ≤ k) (hG : Glue k r) (hD : DictAll k r) : NGLeft k r 22 7 := by
  intro F _ _ _ E _ _ _ _ M hOK V _ _ H hV P hR hT
  refine ⟨fun hP => ⟨NGOrbit0_of hP hR, NGUnimod_of hOK hR.1⟩, fun hP R d0 => ?_⟩
  obtain ⟨hHp, hS⟩ := hD F E M hOK V H hV hk P hR hT hP
  exact hG F E M hOK V H hV hk P hR hT hHp R d0 (hS R d0)
end Formalism.L2.SG.NGDict
