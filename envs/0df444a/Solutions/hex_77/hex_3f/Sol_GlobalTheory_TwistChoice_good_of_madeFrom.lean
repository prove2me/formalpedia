-- Prove2me | solution 1 for GlobalTheory.TwistChoice.good_of_madeFrom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:51:17.998969+00:00
-- url     : https://prove2.me/submissions/1d35afa5-39a5-43aa-b5e4-e30caacd6618

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_8b.hex_aa.Thm_Formalism_MainNotions_twistedAt_conj
import Theorems.hex_b7.hex_f7.Thm_GlobalTheory_TwistChoice_Follows_exists_good
import Theorems.hex_f0.hex_76.Thm_GlobalTheory_TwistChoice_Follows_fst_heq
import Theorems.hex_05.hex_23.Thm_GlobalTheory_TwistChoice_Follows_samePlace
import Theorems.hex_b4.hex_f9.Thm_GlobalTheory_TwistChoice_ReadsAt_samePlace
import Theorems.hex_b6.hex_8a.Thm_GlobalTheory_TwistChoice_firstPass_spec
import Theorems.hex_52.hex_07.Thm_GlobalTheory_TwistChoice_readsAt_of_tie
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
end GlobalTheory.TwistChoice
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
theorem solution {N₀ : D₀.ntw.Tw → ℕ} {A : Finset ℕ} {C : NChoice D} (hI : FirstInputs D₀ E₀ N₀)
    (h : MadeFrom D₀ E₀ N₀ A D C E) (ht : NChTie D C) (hG : IsGalois ℚ ↥D.LL0) :
    TwConjAt D C ∧ ∃ N S, TwGoodAt D C ⟨E, N, S⟩ := by
  obtain ⟨hs, hg⟩ := firstPass_spec hI A
  obtain ⟨N, S, hN⟩ := h.1.exists_good N₀ (firstPass D₀ E₀ N₀ A).1
  refine ⟨fun w hw => ⟨?_, (h.2 w hw).2⟩, N, S, fun w hw => ?_⟩
  · obtain ⟨p, hp, h1⟩ := (h.2 w hw).1
    obtain ⟨p', hp', h2⟩ := (h.2 _ ((twistedAt_conj D w).2 hw)).1
    have h3 := hs.2.2.1 p hp p' hp' _ _ ((h.1.samePlace (h.1.fst_heq h1) (h.1.fst_heq h2) _ _).2
      (((readsAt_of_tie ht w).conj hG).samePlace (readsAt_of_tie ht _)))
    exact eq_of_heq (h2.symm.trans (h3 ▸ h1))
  · obtain ⟨p, hp, h1⟩ := (h.2 w hw).1
    exact hN p _ h1 (hg p hp)
