-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.level_from_reps_harish_chandra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:12:20.643037+00:00
-- url     : https://prove2.me/submissions/242d2339-92be-47d3-9b73-bc6f195cb089

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_18.hex_61.Thm_Formalism_MainNotions_S_Inh_block_rep_is_hc_type_W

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
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (u u' : Fin (k0 + 1) → ℝ) (h : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u σ)
    (h' : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u' σ') (hint : ∀ i, ∃ m : ℤ, u i - u' i = m) :
    (levelFromCompactRepresentations k0 r Hp Hq σ σ').HC u u' :=
  ⟨block_rep_is_hc_type_W k0 r u σ h, block_rep_is_hc_type_W k0 r u' σ' h', hint⟩
end Formalism.MainNotions.S.Inh
