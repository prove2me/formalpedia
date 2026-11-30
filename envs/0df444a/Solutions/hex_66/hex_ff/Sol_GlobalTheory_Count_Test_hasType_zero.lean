-- Prove2me | solution 1 for GlobalTheory.Count.Test.hasType_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:01:14.391838+00:00
-- url     : https://prove2.me/submissions/7a04ee25-c8b7-4659-99ad-5a3c0f5ff04b

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Test
open Formalism.MainNotions.S GlobalTheory.Count
variable (I : AutInst)
namespace GlobalTheory.Count.Test
theorem _root_.solution (x : I.GA) (j : Fin 0 → ℕ) (τ : Fin 0 → ℝ) :
    HasType I x j τ ↔ stepLt I x (1 / 2) = ⊥ := by
  unfold HasType HasFlag
  constructor
  · rintro ⟨S, ⟨h0, -, hlast, -, -, -⟩, -⟩
    rw [← hlast, show (Fin.last 0 : Fin (0 + 1)) = 0 from rfl]
    exact h0
  · intro h
    refine ⟨fun _ => ⊥, ⟨rfl, ?_, h.symm, fun a => a.elim0, fun i => i.elim0, ?_⟩, fun i => i.elim0⟩
    · intro a b hab
      rw [show a = b from Fin.ext (by have := a.2; have := b.2; omega)] at hab
      exact absurd hab (lt_irrefl b)
    · intro t ht
      refine ⟨0, ?_⟩
      show ⊥ = stepLe I x t
      refine (eq_bot_iff.mpr ?_).symm
      rw [← h]
      unfold stepLe stepLt
      apply sSup_le_sSup
      rintro N ⟨h1, h2, h3⟩
      exact ⟨h1, h2, lt_of_le_of_lt h3 ht⟩
end GlobalTheory.Count.Test
