-- Prove2me | solution 2 for GlobalTheory.T.finite_image_tateModule_of_bounded_exponent_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:05.324709+00:00
-- url     : https://prove2.me/submissions/688d2f1d-accd-4712-8878-34b1a3852c99

import Mathlib
import Definitions.hex_c8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageTateModuleOfBoundedExponentComm
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_dc.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageTateModuleOfBoundedExponentCommStatement
import Theorems.hex_44.hex_cb.Thm_GlobalTheory_Proof_FiniteInertiaImage_finite_image_galTate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A] (l : ℕ) [Fact l.Prime] (I : Subgroup (Ω ≃ₐ[K] Ω)), Finite {x : ptOver K Ω ⟶ A // x ^ (l ^ 2) = 1} → (∀ σ τ : Ω ≃ₐ[K] Ω, galTate A l σ * galTate A l τ = galTate A l τ * galTate A l σ) → (∃ E : ℕ, 0 < E ∧ ∀ σ ∈ I, galTate A l σ ^ E = 1) → (galTate A l '' (I : Set (Ω ≃ₐ[K] Ω))).Finite := by
  first | exact @GlobalTheory.Proof.FiniteInertiaImage.finite_image_galTate | exact GlobalTheory.Proof.FiniteInertiaImage.finite_image_galTate | (intros; apply GlobalTheory.Proof.FiniteInertiaImage.finite_image_galTate <;> assumption)
end _root_.GlobalTheory.T
