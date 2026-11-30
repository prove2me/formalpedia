-- Prove2me | solution 1 for GlobalTheory.T.orbit_affine_neighbourhood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:42:03.421899+00:00
-- url     : https://prove2.me/submissions/a3237611-3407-4b55-9cd8-c6e7f0d8b2ff

import Mathlib
import Definitions.hex_1f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitAffineNeighbourhood
import Mathlib
import Definitions.hex_a9.hex_d1.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__RegularHypothesesAndConclusion_0659ccbe52365dd5
import Definitions.hex_0c.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HasAffineChartId
import Definitions.hex_3a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitAffineNeighbourhoodStatement
import Theorems.hex_3a.hex_f9.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_exists_stable_affine_nbhd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.FreeQuot
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Scheme.{0}} (G X : Over S) [GrpObj G] [ModObj G X], IsFiniteLocallyFree G.hom → ∀ (x : X.left) (U : X.left.Opens), IsAffineOpen U → orbit G X x ⊆ U → ∃ (V : X.left.Opens) (W : S.Opens), x ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen W ∧ V ≤ X.hom ⁻¹ᵁ W ∧ (γ[G, X] : G ⊗ X ⟶ X).left ⁻¹ᵁ V = (snd G X).left ⁻¹ᵁ V := by
  first | exact @GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd.exists_stable_affine_nbhd | exact GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd.exists_stable_affine_nbhd | (intros; apply GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd.exists_stable_affine_nbhd <;> assumption)
end _root_.GlobalTheory.T
