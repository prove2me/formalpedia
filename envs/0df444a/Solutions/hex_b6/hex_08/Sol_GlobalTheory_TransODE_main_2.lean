-- Prove2me | solution 2 for GlobalTheory.TransODE.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:53:33.63061+00:00
-- url     : https://prove2.me/submissions/6502095f-1f5a-4f63-901c-4573b14b3132

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_df.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationInvariant
import Theorems.hex_2a.hex_57.Thm_GlobalTheory_TransODE_mem_of_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TransODE
open NormedSpace
namespace GlobalTheory.TransODE
theorem _root_.solution : ∀ (G : Type) [Group G] (W : Submodule ℂ (G → ℂ)) (γ : ℝ → G), FiniteDimensional ℂ W → γ 0 = 1 → (∀ ψ ∈ W, ∃ ψ' ∈ W, ∀ (g : G) (t : ℝ), HasDerivAt (fun τ : ℝ => ψ (γ τ * g)) (ψ' (γ t * g)) t) → ∀ ψ ∈ W, ∀ t : ℝ, (fun g => ψ (γ t * g)) ∈ W :=
  fun G _ W γ hfin hγ hder => mem_of_translate G W γ hfin hγ hder
end GlobalTheory.TransODE
