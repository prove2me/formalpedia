-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E.E3.asm.hull_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:26.413481+00:00
-- url     : https://prove2.me/submissions/ed689a58-8e8e-4c48-a96d-15ef48cfae9b

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB.E.E3.asm
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.E.E3.asm
theorem _root_.solution {N : ℕ} {S : Set (Sm E N)} (h : ∀ φ ∈ S, φ = 0) : hull S = ⊥ := by
  refine le_bot_iff.1 (sInf_le ⟨fun φ hφ => ?_, ?_⟩)
  · rw [h φ hφ]; exact Submodule.zero_mem _
  · intro o φ hφ
    rw [(Submodule.mem_bot ℂ).1 hφ, map_zero]; exact Submodule.zero_mem _
end PositivityTheory.Rg.BcB.E.E3.asm
