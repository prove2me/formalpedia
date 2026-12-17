-- Prove2me | solution 1 for GlobalTheory.T.subsingleton_ht_one_genericFibre_of_sh_etale_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:52.094486+00:00
-- url     : https://prove2.me/submissions/c259b768-3a0c-498c-814d-960753e7798e

import Mathlib
import Definitions.hex_ab.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyGenericFibreHenselLineSubsing
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyGenericFibreHenselLineSubsingStatement
import Theorems.hex_2c.hex_d5.Thm_GlobalTheory_LocAcycDegOne_tateTwistCohomology_genericFibre_henselLine_subsingleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], AIC T → IsUnit (q : T) → ∀ (A : Type) [CommRing A] [Algebra (Polynomial T) A] [Algebra T A] [IsScalarTower T (Polynomial T) A], SH A → (∀ a : A, ∃ (E : Type) (_ : CommRing E) (_ : Algebra (Polynomial T) E) (_ : Algebra.Etale (Polynomial T) E) (φ : E →ₐ[Polynomial T] A), a ∈ φ.range) → ∀ i : ℤ, Subsingleton (Ht q (sp (TensorProduct T (FractionRing T) A)) 1 i) := by
  first | (exact @GlobalTheory.LocAcycDegOne.tateTwistCohomology_genericFibre_henselLine_subsingleton) | (exact GlobalTheory.LocAcycDegOne.tateTwistCohomology_genericFibre_henselLine_subsingleton) | (intros; apply GlobalTheory.LocAcycDegOne.tateTwistCohomology_genericFibre_henselLine_subsingleton  <;> assumption)
end _root_.GlobalTheory.T
