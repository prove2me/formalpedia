-- Prove2me | solution 1 for GlobalTheory.T.hodge_gram_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:11.583432+00:00
-- url     : https://prove2.me/submissions/5b0c70b2-1252-420d-b4b8-c13dd82e832c

import Mathlib
import Definitions.hex_64.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombination
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_fb.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombinationStatement
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_CompanionTheory_Relay_hodge_gram_linear_combination
import Theorems.hex_44.hex_51.Thm_PositivityTheory_Xgf_hodge_gram_linear_combination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (L : LB G.left) (x : Sp ℂ ⟶ S) (n n' : ℕ) (v : Fin n → (epsAt x ⟶ G)) (v' : Fin n' → (epsAt x ⟶ G)) (Γ : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n') (Fin n) ℂ), (∀ k, IsTanAt G x (v k)) → IsHodgeGram G L x v Γ → (∀ k, IsComb (A k) v (v' k)) → IsHodgeGram G L x v' (A * Γ * Aᴴ) := by
  first | exact @GlobalTheory.CompanionTheory.Relay.hodge_gram_linear_combination | exact GlobalTheory.CompanionTheory.Relay.hodge_gram_linear_combination | (intros; apply GlobalTheory.CompanionTheory.Relay.hodge_gram_linear_combination <;> assumption)
end _root_.GlobalTheory.T
