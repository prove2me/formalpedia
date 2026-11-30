-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.level_from_reps_hyp_restrict_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:47:55.696985+00:00
-- url     : https://prove2.me/submissions/d2b19ba7-0d2c-47d0-ab3b-5c42e727c458

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_b7.hex_e0.Thm_Formalism_MainNotions_S_Inh_level_from_reps_restrict_down
import Theorems.hex_8b.hex_ad.Thm_Formalism_MainNotions_S_Inh_hyp_transport_along_level_eq
import Theorems.hex_76.hex_9e.Thm_Formalism_MainNotions_S_Inh_level_from_reps_hyp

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
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace u ρ ∧ Interlace u' ρ) (i r' : ℕ) (h : i + r' = r) :
    HypC ((levelFromCompactRepresentations k0 r Hp Hq σ σ').down i r' h) u u' I := by
  obtain ⟨_, H''⟩ := hyp_transport_along_level_eq k0 r' Hp Hq σ σ' _ (level_from_reps_restrict_down k0 r Hp Hq σ σ' i r' h) u u' I
    (level_from_reps_hyp k0 r' Hp Hq σ σ' u u' I hσ hσ' hint hI hρ)
  exact H''
end Formalism.MainNotions.S.Inh
