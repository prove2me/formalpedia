-- Prove2me | solution 1 for Formalism.MainNotions.Pk.DesignChoices.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:42:01.081293+00:00
-- url     : https://prove2.me/submissions/34579f21-63ae-4ea4-8724-0ef0d9177777

import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_fa.hex_c9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DGamMink
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
namespace DesignChoices
theorem _root_.solution {𝒞 𝒞' : FamClass} {C0 : ℝ} {cT : ℝ → ℝ → ℝ} (h : DesignChoices 𝒞 C0 cT)
    (hs : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → 𝒞' Fm) : DesignChoices 𝒞' C0 cT := by
  obtain ⟨ε0, h0, h⟩ := h
  refine ⟨ε0, h0, fun eps he hle K => ?_⟩
  obtain ⟨Fm, CH, C5, Cb, hc, rest⟩ := h eps he hle K
  exact ⟨Fm, CH, C5, Cb, hs Fm hc, rest⟩
end DesignChoices
end Formalism.MainNotions.Pk
