-- Prove2me | solution 1 for GlobalTheory.T.hodge_metric_frame_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:45:54.617997+00:00
-- url     : https://prove2.me/submissions/94c1ba84-7f29-4654-ae68-37a1a55c8359

import Mathlib
import Definitions.hex_c9.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeMetricFrameInner
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_22.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeMetricFrameInnerStatement
import Theorems.hex_af.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Sl_FrameGram_inner_eq_pi_herm
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (σ : L →+* ℂ) (a : D.Frame σ) (x y : D.B.carrier) (c c' : Fin D.g → ℂ), D.IsVec a x c → D.IsVec a y c' → ((D.B.metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] y) : ℂ) = Real.pi * a.herm c' c := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.FrameGram.inner_eq_pi_herm | exact GlobalTheory.CompanionTheory.Ar.Sl.FrameGram.inner_eq_pi_herm | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.FrameGram.inner_eq_pi_herm <;> assumption)
end _root_.GlobalTheory.T
