-- Prove2me | solution 1 for GlobalTheory.T.flat_of_essentiallyEtale_local_algebras
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:32:48.844957+00:00
-- url     : https://prove2.me/submissions/3938b31d-dc3c-4ffb-8eca-7d55ee2fbeef

import Mathlib
import Definitions.hex_af.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfEssentiallyEtaleLocalAlgebras
import Definitions.hex_8a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfEssentiallyEtaleLocalAlgebrasStatement
import Theorems.hex_6f.hex_c9.Thm_GlobalTheory_flat_of_essEtale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R L₁ L₂ : Type) [CommRing R] [CommRing L₁] [CommRing L₂] [Algebra R L₁] [Algebra R L₂] [Algebra L₁ L₂] [IsScalarTower R L₁ L₂], (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] L₁)) → (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] L₂)) → Module.Flat L₁ L₂ := by
  first | exact @GlobalTheory.flat_of_essEtale | exact GlobalTheory.flat_of_essEtale | (intros; apply GlobalTheory.flat_of_essEtale <;> assumption)
end _root_.GlobalTheory.T
