-- Prove2me | solution 1 for GlobalTheory.Core.Rk.PsiInt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:12.275881+00:00
-- url     : https://prove2.me/submissions/10434917-4e08-48e6-90fb-03cd80537892

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
namespace PsiInt
theorem _root_.solution {N N' : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V} (h : PsiInt D u N) (hle : N' ≤ N) :
    PsiInt D u N' := ⟨h.1, fun x hx => h.2 x (hle hx)⟩
end PsiInt
end GlobalTheory.Core.Rk
