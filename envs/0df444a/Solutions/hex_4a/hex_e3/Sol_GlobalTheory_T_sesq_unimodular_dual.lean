-- Prove2me | solution 1 for GlobalTheory.T.sesq_unimodular_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:41.377739+00:00
-- url     : https://prove2.me/submissions/a3084d68-2f94-4d77-af15-61a16b7b6775

import Mathlib
import Definitions.hex_ad.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqUnimodularDual
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_ac.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqUnimodularDualStatement
import Theorems.hex_f3.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Fl_unimodularity_sesq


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), (∀ y, (∀ x, sesq D x y = 0) → y = 0) ∧ ∀ f : D.La →ₗ[𝓞 E] E, (∀ δ ∈ differentIdeal ℤ (𝓞 E), ∀ x, ∃ b : 𝓞 E, (δ : E) * f x = b) → ∃ y, ∀ x, f x = sesq D x y := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fl.unimodularity_sesq | exact GlobalTheory.CompanionTheory.Ar.Fl.unimodularity_sesq | (intros; apply GlobalTheory.CompanionTheory.Ar.Fl.unimodularity_sesq <;> assumption)
end _root_.GlobalTheory.T
