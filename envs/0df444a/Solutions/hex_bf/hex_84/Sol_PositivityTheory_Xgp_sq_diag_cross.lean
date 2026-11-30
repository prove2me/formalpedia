-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_diag.cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:37:59.988788+00:00
-- url     : https://prove2.me/submissions/cec44bde-46dd-4851-bfd7-8d6e6d1e36b7

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_f8.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagPull
import Definitions.hex_77.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_diag
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {d : ℕ} {k₀ : K}
  {xi2 : K → ℤ} (Q : AlgSq P d k₀ xi2)
namespace PositivityTheory.Xgp.sq_diag
theorem _root_.solution (n : ℕ) (i j : ι k₀) :
    (X (Q.v 0 ⟨k₀, i⟩) : MRing Q.ιW) ^ n * X (Q.v 1 ⟨k₀, j⟩) ^ n -
      (X (Q.v 1 ⟨k₀, i⟩) : MRing Q.ιW) ^ n * X (Q.v 0 ⟨k₀, j⟩) ^ n ∈ Q.Δ := by
  have h := Q.diag i j
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ((X (Q.v 0 ⟨k₀, i⟩) : MRing Q.ιW) * X (Q.v 1 ⟨k₀, j⟩))
    (X (Q.v 0 ⟨k₀, j⟩) * X (Q.v 1 ⟨k₀, i⟩)) n
  have e : (X (Q.v 0 ⟨k₀, i⟩) : MRing Q.ιW) ^ n * X (Q.v 1 ⟨k₀, j⟩) ^ n -
      (X (Q.v 1 ⟨k₀, i⟩) : MRing Q.ιW) ^ n * X (Q.v 0 ⟨k₀, j⟩) ^ n =
      (X (Q.v 0 ⟨k₀, i⟩) * X (Q.v 1 ⟨k₀, j⟩)) ^ n - (X (Q.v 0 ⟨k₀, j⟩) * X (Q.v 1 ⟨k₀, i⟩)) ^ n := by ring
  rw [e, hc]
  exact Q.Δ.mul_mem_right _ h
end PositivityTheory.Xgp.sq_diag
