-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.hyp_level_of_highest_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:39:48.315685+00:00
-- url     : https://prove2.me/submissions/37b22d30-ed8c-4bf0-a5ad-42eb0c1edd23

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
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k0 r : ℕ) (u u' : Fin (k0 + 1) → ℝ) (I : Set ℝ) (h : HighestWeightRepExists (k0 + 1) u)
    (h' : HighestWeightRepExists (k0 + 1) u') (hint : ∀ i, ∃ m : ℤ, u i - u' i = m) (hI : Formalism.MainNotions.S.IsCutS u u' I)
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace u ρ ∧ Interlace u' ρ) :
    ∃ (L : Lev) (hk : L.k0 = k0), L.r = r ∧
      HypC L (fun i => u (Fin.cast (by rw [hk]) i)) (fun i => u' (Fin.cast (by rw [hk]) i)) I := by
  obtain ⟨H, i1, i2, σ, hσ⟩ := h
  obtain ⟨H', i1', i2', σ', hσ'⟩ := h'
  have := hσ.2.1
  have := hσ'.2.1
  exact ⟨levelFromCompactRepresentations k0 r H H' σ σ', rfl, rfl, level_from_representations_standard _ _ _ _ _ _, level_from_reps_harish_chandra k0 r H H' σ σ' u u' hσ hσ' hint, hI, hρ⟩
end Formalism.MainNotions.S.Inh
