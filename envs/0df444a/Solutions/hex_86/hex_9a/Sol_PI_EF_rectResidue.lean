-- Prove2me | solution 1 for PI.EF.rectResidue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:17:15.628344+00:00
-- url     : https://prove2.me/submissions/53bff16d-97df-498b-a040-e649f3fb50c7

import Definitions.hex_54.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_GoodHeightExists
import Definitions.hex_2f.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_RectIntEqZeroOfDifferentiableOn
import Definitions.hex_3d.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_RectProofs
import Theorems.hex_6a.hex_6c.Thm_PI_EF_Rect_rect_residue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.EF
open Complex
namespace PI.EF
theorem _root_.solution : RectResidue := by
  intro x₀ x₁ y₀ y₁ H Z wt e u hu h1 h2 h3 h4 hH hZ
  exact Rect.rect_residue (z := ⟨x₀, y₀⟩) (w := ⟨x₁, y₁⟩) Z wt e hu
    ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩ hH
    (fun ρ hρ => ⟨(hZ ρ hρ).1, (hZ ρ hρ).2⟩)
end PI.EF
