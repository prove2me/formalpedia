-- Prove2me | solution 1 for Formalism.MainNotions.Closed.withTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:58:19.844486+00:00
-- url     : https://prove2.me/submissions/f4acc635-8638-4fe7-944d-d589a8f51325

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
namespace Closed
theorem _root_.solution {𝒞 : FamClass} {P : ∀ {eps : ℝ}, FamP eps → ℝ → Prop} (h : Closed 𝒞 P) :
    Closed (WithTw 𝒞) P := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, fun e he hle => ?_⟩
  obtain ⟨K, hK⟩ := h e he hle
  exact ⟨K, fun Fm CH hc hL => hK Fm CH hc.1 hL⟩
end Closed
end Formalism.MainNotions
