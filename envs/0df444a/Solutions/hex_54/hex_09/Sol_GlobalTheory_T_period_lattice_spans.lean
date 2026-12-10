-- Prove2me | solution 1 for GlobalTheory.T.period_lattice_spans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:48:54.954429+00:00
-- url     : https://prove2.me/submissions/c3db4765-917e-4870-add6-896aab70350c

import Mathlib
import Definitions.hex_ef.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeSpans
import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_b4.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeSpansStatement
import Theorems.hex_73.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Flat_span_per_eq_top
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (g n : ℕ) (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (B : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (R →+* ℂ)) (e : FamExp G M B ψ), IsSemiAbelian G → ∀ b ∈ B, Submodule.span ℂ (e.per b) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.span_per_eq_top | exact GlobalTheory.CompanionTheory.Ar.Flat.span_per_eq_top | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.span_per_eq_top <;> assumption)
end _root_.GlobalTheory.T
