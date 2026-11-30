-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V3.LG.LiteratureBoundAbsoluteAtPoints.on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:09:32.89738+00:00
-- url     : https://prove2.me/submissions/442c7df4-1867-48f1-9035-78dfe2e349e2

import Mathlib
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
import Definitions.hex_a6.hex_a7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_AntitoneWeightsLemma_LiteratureFamilyBoundOfMembers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V3 Formalism.MainNotions.V.Pf.V3.LG
open Formalism.MainNotions.UnitaryThreeHeightBounds
variable {D : D7} (V : VData D)
variable {V}
variable (D V)
variable {D V}
namespace Formalism.MainNotions.V.Pf.V3.LG
namespace LiteratureBoundAbsoluteAtPoints
theorem _root_.solution (h : LiteratureBoundAbsoluteAtPoints) (𝒞 : ∀ D : D7, VData D → Prop) : LiteratureBoundAbsoluteOnClass 𝒞 :=
  fun C₃ B₃ C₂ B₂ => let ⟨C₁, C₂', h'⟩ := h C₃ B₃ C₂ B₂; ⟨C₁, C₂', fun D V _ => h' D V⟩
end LiteratureBoundAbsoluteAtPoints
end Formalism.MainNotions.V.Pf.V3.LG
