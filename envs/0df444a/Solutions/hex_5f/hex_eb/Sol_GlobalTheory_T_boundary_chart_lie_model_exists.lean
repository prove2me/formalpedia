-- Prove2me | solution 1 for GlobalTheory.T.boundary_chart_lie_model_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:25:03.425867+00:00
-- url     : https://prove2.me/submissions/a66afc40-5b79-449a-9b25-611246ff99b1

import Mathlib
import Definitions.hex_f3.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieModelExists
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_a2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieModelExistsStatement
import Theorems.hex_ca.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_QuotUnif_frame_lieModel_fibre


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (n a : ℕ) (C : Flat.BdryChart Xo σ n a) (u : Fin n → ℂ), ∃ Mz : LieModel C.t.G (spMap (C.ψ u)) (Fin C.g → ℂ), ∀ e : Fin C.g → C.R, C.M.Lifts (C.ψ u) (𝟙 _) e (Mz.pt fun i => C.ψ u (e i)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.QuotUnif.frame_lieModel_fibre | exact GlobalTheory.CompanionTheory.Ar.QuotUnif.frame_lieModel_fibre | (intros; apply GlobalTheory.CompanionTheory.Ar.QuotUnif.frame_lieModel_fibre <;> assumption)
end _root_.GlobalTheory.T
