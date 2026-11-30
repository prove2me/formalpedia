-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.level_from_reps_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:38:05.54848+00:00
-- url     : https://prove2.me/submissions/c1859f4d-3bda-4d6c-aac9-5bc2d4b105fc

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_f8.hex_7a.Thm_Formalism_MainNotions_S_Inh_level_from_representations_standard
import Theorems.hex_a6.hex_56.Thm_Formalism_MainNotions_S_Inh_level_from_reps_harish_chandra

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
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u σ) (hσ' : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u' σ')
    (hint : ∀ i, ∃ m : ℤ, u i - u' i = m) (hI : Formalism.MainNotions.S.IsCutS u u' I)
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace u ρ ∧ Interlace u' ρ) : HypC (levelFromCompactRepresentations k0 r Hp Hq σ σ') u u' I :=
  ⟨level_from_representations_standard _ _ _ _ _ _, level_from_reps_harish_chandra k0 r Hp Hq σ σ' u u' hσ hσ' hint, hI, hρ⟩
end Formalism.MainNotions.S.Inh
