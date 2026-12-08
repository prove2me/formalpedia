-- Prove2me | solution 3 for GlobalTheory.UPel.HT.LieLin.mem_eigSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:21.546089+00:00
-- url     : https://prove2.me/submissions/b7335156-fddb-4dff-8f48-0b1c628755ee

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold eigSub; first | tauto | simp_all | grind | aesop)
