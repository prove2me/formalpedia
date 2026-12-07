-- Prove2me | solution 2 for GlobalTheory.UPel.HT.LieLin.mem_eigSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:45:57.505565+00:00
-- url     : https://prove2.me/submissions/c2438b21-3afd-4c80-8401-f22ebbb3341f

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
theorem solution {μ : O →+* Module.End T V} {τ : O →+* T} {v : V} :
    v ∈ eigSub μ τ ↔ ∀ c, μ c v = τ c • v := by 
  exact Iff.rfl
