-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieLin.mem_eigSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:40:59.272334+00:00
-- url     : https://prove2.me/submissions/9cb1bde5-b061-4e7b-b24c-da356744ad6d

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
open NumberField
variable {O T V : Type} [CommRing O] [CommRing T] [AddCommGroup V] [Module T V]
namespace GlobalTheory.UPel.HT.LieLin
theorem _root_.solution {μ : O →+* Module.End T V} {τ : O →+* T} {v : V} :
    v ∈ eigSub μ τ ↔ ∀ c, μ c v = τ c • v := Iff.rfl
end GlobalTheory.UPel.HT.LieLin
