-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.rho_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:06:34.882072+00:00
-- url     : https://prove2.me/submissions/c7cb7ad2-a22c-4589-afab-91b57e5e8918

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Theorems.hex_97.hex_64.Thm_PositivityTheory_Xgp_c_cov_self_val_zpow
import Theorems.hex_d9.hex_e8.Thm_PositivityTheory_Xgp_c_cov_self_val_prod
import Theorems.hex_43.hex_05.Thm_PositivityTheory_Xgp_c_cov_self_x_chart_ne_zero_of_goodAt
import Theorems.hex_eb.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isValueAt_ratio
import Theorems.hex_8a.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_coord_ne_zero_of_notMem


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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
variable {M} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
variable {zb : (Σ k, baseIdx ι M.blk k) → ℂ}
namespace PositivityTheory.Xgp.c_cov_self
theorem _root_.solution (hz : zb ∈ mcPts (mCoordIdeal M.x)) (g₁ : M.GoodAt F₁ (mCoordIdeal zb))
    (g₂ : M.GoodAt F₂ (mCoordIdeal zb)) (p : Ψ × Fin N) : IsValueAt M.x (rho M F₁ F₂ p) zb (rhoC M F₁ F₂ p zb) :=
  val_prod _ _ _ fun k => val_zpow
    (CPts.isValueAt_ratio (x_chart_ne_zero_of_goodAt hz g₁ k) (An.coord_ne_zero_of_notMem (g₁.1 k)))
    (div_ne_zero (x_chart_ne_zero_of_goodAt hz g₂ k) (x_chart_ne_zero_of_goodAt hz g₁ k))
    (div_ne_zero (An.coord_ne_zero_of_notMem (g₂.1 k)) (An.coord_ne_zero_of_notMem (g₁.1 k))) _
end PositivityTheory.Xgp.c_cov_self
