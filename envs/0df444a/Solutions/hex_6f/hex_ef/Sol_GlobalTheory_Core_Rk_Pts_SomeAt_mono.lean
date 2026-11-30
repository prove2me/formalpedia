-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.SomeAt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:42:20.571512+00:00
-- url     : https://prove2.me/submissions/9e3dd7b9-c1d2-4b49-9ff9-ce756bb5e074

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq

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
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)
variable {F}
namespace GlobalTheory.Core.Rk.Pts
namespace SomeAt
theorem _root_.solution {Q Q' : ℝ → ∀ D : D7, D.what₂.Word → Prop} (h : F.SomeAt Q) (x₁ : ℝ)
    (hq : ∀ x, x₁ ≤ x → ∀ i u, Q x (F.D x i) u → Q' x (F.D x i) u) : F.SomeAt Q' := by
  obtain ⟨x₀, h⟩ := h
  refine ⟨max x₀ x₁, fun x hx i₀ u₀ hu => ?_⟩
  obtain ⟨i, h1, h2, u, h3⟩ := h x (le_of_max_le_left hx) i₀ u₀ hu
  exact ⟨i, h1, h2, u, hq x (le_of_max_le_right hx) i u h3⟩
end SomeAt
end GlobalTheory.Core.Rk.Pts
