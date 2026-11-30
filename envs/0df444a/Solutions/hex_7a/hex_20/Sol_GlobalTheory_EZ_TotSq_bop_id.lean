-- Prove2me | solution 1 for GlobalTheory.EZ.TotSq.bop_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:25:47.003478+00:00
-- url     : https://prove2.me/submissions/319e50c0-205f-44b5-ab1a-264a8fab66e3

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.TotSq
namespace GlobalTheory.EZ.TotSq
theorem _root_.solution (n m : ℕ) : bop (𝟙 (SimplexCategory.mk n)) (𝟙 (SimplexCategory.mk m)) = 𝟙 (bo n m) := rfl
end GlobalTheory.EZ.TotSq
