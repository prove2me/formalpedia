-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.minor_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:31:56.926133+00:00
-- url     : https://prove2.me/submissions/caa5e769-b690-4f9d-b858-cc5c2a5ca103

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Theorems.hex_64.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_eq_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_cov_self
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
variable {N : ℕ}
namespace PositivityTheory.Xgp.c_cov_self
theorem _root_.solution {R : Type} [CommRing R] (A : Matrix (Fin N) (Fin N) R) (a b : Fin N) :
    minorIJ A {a} {b} = A a b := by
  rw [MinorCalc.minorIJ_eq_det A {a} {b} 1 (Finset.card_singleton a) (Finset.card_singleton b), Matrix.det_unique,
    Matrix.submatrix_apply]
  congr 1
  · exact Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ _ _)
  · exact Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ _ _)
end PositivityTheory.Xgp.c_cov_self
