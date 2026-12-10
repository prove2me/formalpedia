-- Prove2me | solution 2 for GlobalTheory.T.torsion_value_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:18:38.437262+00:00
-- url     : https://prove2.me/submissions/7b8507ec-fa67-4a6c-bbae-ad87ec6c3dfc

import Mathlib
import Definitions.hex_e7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegralStatement
import Theorems.hex_c7.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_integral_torsVal
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K), TorsVal D.t.PP th y N T → IsIntegral ℤ T := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal | exact GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal <;> assumption)
end _root_.GlobalTheory.T
