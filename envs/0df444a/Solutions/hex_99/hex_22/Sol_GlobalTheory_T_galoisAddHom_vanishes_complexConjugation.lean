-- Prove2me | solution 1 for GlobalTheory.T.galoisAddHom_vanishes_complexConjugation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:00:37.09523+00:00
-- url     : https://prove2.me/submissions/13d2ac2f-4a06-47f0-bee3-a01c0f9dd22a

import Mathlib
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisAddHomVanishesComplexConjugation
import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_2b.hex_14.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HilbertClassFieldA
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisAddHomVanishesComplexConjugationStatement
import Theorems.hex_c4.hex_4f.Thm_GlobalTheory_addHom_complexConjugation_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.HilbertClassField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O],
    (l ≠ 2 ∨ InfinitePlace.nrRealPlaces E = 0) →
    ∀ (M : Type) [AddCommGroup M] [Module O M] (z : G E Ω → M), (∀ g h, z (g * h) = z g + z h) →
    ∀ (c : Ω ≃ₐ[E] Ω), IsComplexConjugation c → z c = 0 := by
  first | exact @GlobalTheory.addHom_complexConjugation_eq_zero | exact GlobalTheory.addHom_complexConjugation_eq_zero | (intros; apply GlobalTheory.addHom_complexConjugation_eq_zero <;> assumption)
end _root_.GlobalTheory.T
