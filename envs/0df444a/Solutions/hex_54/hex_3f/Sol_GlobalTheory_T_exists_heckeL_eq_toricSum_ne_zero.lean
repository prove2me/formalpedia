-- Prove2me | solution 1 for GlobalTheory.T.exists_heckeL_eq_toricSum_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:51:21.012544+00:00
-- url     : https://prove2.me/submissions/71d69b6a-c2a0-4b7c-8253-3c3de76fdcce

import Mathlib
import Definitions.hex_01.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeLEqToricSumNeZero
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeLEqToricSumNeZeroStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5e.hex_70.Thm_GlobalTheory_ToricValue_exists_heckeL_toricSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (I : Type) [Fintype I] (φ : I → H.E →+* ℂ) (s : ℕ) (κ : I → ℕ) (𝔣 : Ideal (OF H.E)) (χ : Formalism.L2.Host.HChar H.E), IsHostDatum H φ s κ 𝔣 χ → ∃ Λ : ℂ → ℂ, IsHeckeL χ Λ ∧ Λ s ≠ 0 ∧ ∀ T : ℂ, IsToricSum φ s κ 𝔣 χ T ↔ T = Λ s := by
  first | exact @GlobalTheory.ToricValue.exists_heckeL_toricSum | exact GlobalTheory.ToricValue.exists_heckeL_toricSum | (intros; apply GlobalTheory.ToricValue.exists_heckeL_toricSum <;> assumption)
end _root_.GlobalTheory.T
