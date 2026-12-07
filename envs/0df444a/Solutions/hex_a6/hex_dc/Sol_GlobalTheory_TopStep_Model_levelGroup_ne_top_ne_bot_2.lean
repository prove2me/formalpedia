-- Prove2me | solution 2 for GlobalTheory.TopStep.Model.levelGroup_ne_top_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:47.661983+00:00
-- url     : https://prove2.me/submissions/56ca2324-957e-45dc-811a-9b9d06c62c18

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Theorems.hex_48.hex_4d.Thm_GlobalTheory_TopStep_Model_levelGroup_succ_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
namespace GlobalTheory.TopStep.Model
theorem _root_.solution {c : ℕ} (hc : 0 < c) : K1 hN l (c + 1) ≠ ⊤ ∧ K1 hN l c ≠ ⊥ :=
  ⟨ne_top_of_lt (levelGroup_succ_lt hN l hc), ne_bot_of_gt (levelGroup_succ_lt hN l hc)⟩
end GlobalTheory.TopStep.Model
