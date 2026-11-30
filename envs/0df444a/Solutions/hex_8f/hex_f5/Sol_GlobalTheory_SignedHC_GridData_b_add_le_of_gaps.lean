-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.b_add_le_of_gaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:15:39.187509+00:00
-- url     : https://prove2.me/submissions/7dd9ad9d-b87c-4f67-a8a8-252eb84a4636

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData
variable {G : GridData}
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution {H : ℝ} (hH : 0 ≤ H) (hb : ∀ l, 1 ≤ l → l < G.m → (G.b l : ℝ) + H ≤ G.b (l + 1)) :
    ∀ d l, 1 ≤ l → l + d + 1 ≤ G.m → (G.b l : ℝ) + H ≤ G.b (l + d + 1) := by
  intro d
  induction d with
  | zero => intro l hl hm; exact hb l hl (by omega)
  | succ d ih =>
    intro l hl hm
    have h1 := ih l hl (by omega)
    have h2 := hb (l + d + 1) (by omega) (by omega)
    rw [show l + (d + 1) + 1 = l + d + 1 + 1 by omega]
    linarith
end GlobalTheory.SignedHC.GridData
