-- Prove2me | solution 1 for GlobalTheory.T.abelian_bound_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:33:48.304253+00:00
-- url     : https://prove2.me/submissions/17377e4b-5c17-4ff9-aef4-dd2a5e2029c3

import Mathlib
import Definitions.hex_eb.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianBoundConjugate
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_13.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianBoundConjugateStatement
import Theorems.hex_18.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_QuotUnif_abBound_of_conj
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Scheme.{0}) (t : SAB H X) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel t.G ξ Li) (K : Type) (J : K → Type) (y : (Σ k, J k) → Ω) (h : LieMetric M y) (C : ℝ) (z : Sp ℂ ⟶ X), AbBound t h C (spMap (starRingEnd ℂ) ≫ z) → AbBound t h C z := by
  first | exact @GlobalTheory.CompanionTheory.Ar.QuotUnif.abBound_of_conj | exact GlobalTheory.CompanionTheory.Ar.QuotUnif.abBound_of_conj | (intros; apply GlobalTheory.CompanionTheory.Ar.QuotUnif.abBound_of_conj <;> assumption)
end _root_.GlobalTheory.T
