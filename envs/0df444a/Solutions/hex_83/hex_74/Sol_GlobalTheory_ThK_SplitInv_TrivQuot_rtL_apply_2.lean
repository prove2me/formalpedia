-- Prove2me | solution 2 for GlobalTheory.ThK.SplitInv.TrivQuot.rtL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:53.807913+00:00
-- url     : https://prove2.me/submissions/4ab8d76c-7ede-44d5-8327-a5a4e013fc81

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]
namespace GlobalTheory.ThK.SplitInv.TrivQuot
theorem _root_.solution (k : H) (φ : H → ℂ) : rtL k φ = rt k φ := rfl
end GlobalTheory.ThK.SplitInv.TrivQuot
