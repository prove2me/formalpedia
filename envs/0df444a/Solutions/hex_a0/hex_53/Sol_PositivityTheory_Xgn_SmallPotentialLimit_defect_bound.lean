-- Prove2me | solution 1 for PositivityTheory.Xgn.SmallPotentialLimit.defect_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:21:24.409118+00:00
-- url     : https://prove2.me/submissions/caca66d5-472a-4f6d-b7ba-63c4cfd03966

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Theorems.hex_4e.hex_92.Thm_PositivityTheory_Xgn_SmallPotentialLimit_one_le_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmallPotentialLimit
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {e : ℕ} {σ : Type} (S : AnSys e σ)
namespace PositivityTheory.Xgn.SmallPotentialLimit
theorem _root_.solution (a : σ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ S.t₀) {y : S.X} (hy : y ∉ bdry S.s) :
    |S.ph a y - S.phT a t y| ≤ (|S.C| + |S.C₅|) * Real.log (rW S.L S.s y) := by
  obtain ⟨-, hC, hle, -⟩ := (S.reg a).2.2 t h0 h1
  have h2 := hC y
  have h3 := hle y hy
  have h4 := ((S.sing a).2.2.2 y hy).1
  have h5 := one_le_log S y
  rw [abs_of_nonpos (by linarith)]
  have h6 : S.C ≤ |S.C| * Real.log (rW S.L S.s y) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h5)
  have h7 : S.C₅ * Real.log (rW S.L S.s y) ≤ |S.C₅| * Real.log (rW S.L S.s y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  linarith
end PositivityTheory.Xgn.SmallPotentialLimit
