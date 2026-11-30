-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.level_from_reps_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:54:46.336417+00:00
-- url     : https://prove2.me/submissions/2d03bd79-9019-49cd-8f76-b55e5590af7f

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_cf.hex_e8.Thm_Formalism_MainNotions_S_Inh_upper_block_lift_rank_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))
variable (u u' : Fin (k0 + 1) → ℝ) (I : Set ℝ)
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution : (levelFromCompactRepresentations k0 r Hp Hq σ σ').Compat (fun g => σ (upperBlockOfMatrix k0 (r + 1) g))
    (fun g => σ' (upperBlockOfMatrix k0 (r + 1) g)) := by
  intro g
  have hb := upper_block_lift_rank_eq k0 r g
  exact ⟨by show σ (upperBlockOfMatrix k0 r g) = σ (upperBlockOfMatrix k0 (r + 1) (ι1 g)); rw [hb],
    by show σ' (upperBlockOfMatrix k0 r g) = σ' (upperBlockOfMatrix k0 (r + 1) (ι1 g)); rw [hb]⟩
end Formalism.MainNotions.S.Inh
