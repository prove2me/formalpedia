-- Prove2me | solution 1 for GlobalTheory.T.period_transformation_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:41:16.107524+00:00
-- url     : https://prove2.me/submissions/01695d5f-cb3b-432d-9247-9151599de542

import Mathlib
import Definitions.hex_ee.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitary
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_4d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitaryStatement
import Theorems.hex_a2.hex_88.Thm_GlobalTheory_PeriodBlock_exists_block
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dd : Datum H) (g p : ℕ) (ty : Fin g → (E →+* ℂ)) (τ : E →+* ℂ) (ρ : Fin p → Fin g), Function.Injective ρ → (∀ i, ty i = τ ↔ i ∈ Set.range ρ) → ∀ (P P' : Dd.La →+ (Fin g → ℂ)), IsPeriod Dd ty P → IsPeriod Dd ty P' → ∀ (gam : Dd.La ≃ₗ[𝓞 E] Dd.La) (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)), (∀ a, P' (gam a) = h (P a)) → ∃ Hm : Matrix (Fin p) (Fin p) ℂ, IsUnit Hm ∧ ∀ (v : Fin g → ℂ) (a : Fin p), h v (ρ a) = ∑ b, Hm a b * v (ρ b) := by
  first | exact @GlobalTheory.PeriodBlock.exists_block | exact GlobalTheory.PeriodBlock.exists_block | (intros; apply GlobalTheory.PeriodBlock.exists_block <;> assumption)
end _root_.GlobalTheory.T
