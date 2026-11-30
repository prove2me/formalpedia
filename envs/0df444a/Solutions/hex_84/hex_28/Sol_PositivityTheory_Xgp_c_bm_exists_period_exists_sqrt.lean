-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_period.exists_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:33:42.496826+00:00
-- url     : https://prove2.me/submissions/e6899723-e4f3-4d36-a554-3c18fc61b288

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_f6.hex_26.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PeriodGramConj
import Definitions.hex_6c.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenDet
import Definitions.hex_7c.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodMatrix
import Theorems.hex_ba.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_nonneg
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_aa.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
open scoped MatrixOrder
namespace PositivityTheory.Xgp.c_bm_exists_period
theorem _root_.solution {m : Type} [Fintype m] [DecidableEq m] {G : Matrix m m ℂ} (h : G.PosDef) :
    ∃ R : Matrix m m ℂ, G = Rᴴ * R ∧ R.det ≠ 0 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  refine ⟨R, by rw [hR, star_eq_conjTranspose], ?_⟩
  intro h0
  have hz : G.det = 0 := by
    rw [hR, star_eq_conjTranspose, det_mul, h0, mul_zero]
  have hu := (Matrix.isUnit_iff_isUnit_det G).mp h.isUnit
  rw [hz] at hu
  exact not_isUnit_zero hu
end PositivityTheory.Xgp.c_bm_exists_period
