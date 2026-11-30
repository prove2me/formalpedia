-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertZeta.eq_of_mem_cosetsIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T17:21:36.265061+00:00
-- url     : https://prove2.me/submissions/a9f669ce-ef7a-4c10-bb65-9b465deea689

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_de.hex_88.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DoubleCosetSwap
import Theorems.hex_59.hex_f6.Thm_GlobalTheory_CompanionTheory_InertZeta_mem_cosetsIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertZeta
variable {G : Type} [Group G] {K : Subgroup G}
namespace GlobalTheory.CompanionTheory.InertZeta
theorem _root_.solution {hK : IsCommensurated K} {f : G → ℂ} (hf : IsBiInv K f) {g : G} {x : G ⧸ K}
    (hx : x ∈ cosetsIn hK g) : f x.out = f g := by
  obtain ⟨a, ha, b, hb, h⟩ := DoubleCoset.mem_doubleCoset.mp (mem_cosetsIn.mp hx)
  rw [h]
  exact hf ⟨a, ha⟩ ⟨b, hb⟩ g
end GlobalTheory.CompanionTheory.InertZeta
