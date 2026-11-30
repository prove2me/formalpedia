-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_diag.exists_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:05.423248+00:00
-- url     : https://prove2.me/submissions/2d5921e9-f0da-4de3-9dda-71ca6ddc4b1a

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_f8.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagPull
import Definitions.hex_77.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDiag
import Theorems.hex_bd.hex_5f.Thm_PositivityTheory_Xgp_sq_diag_block_surj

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
theorem _root_.solution {z : (Σ k, Q.ιW k) → ℂ} (hz : z ∈ mcPts Q.Δ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i : ι k₀, z (Q.v 1 ⟨k₀, i⟩) = c * z (Q.v 0 ⟨k₀, i⟩) := by
  have hmin : ∀ i k : ι k₀, z (Q.v 0 ⟨k₀, i⟩) * z (Q.v 1 ⟨k₀, k⟩) - z (Q.v 0 ⟨k₀, k⟩) * z (Q.v 1 ⟨k₀, i⟩) = 0 := by
    intro i k
    have := hz.2 _ (Q.diag i k)
    simpa using this
  obtain ⟨a, ha⟩ := hz.1 (Q.κ 0 k₀)
  obtain ⟨i, hi⟩ := block_surj Q 0 k₀ a
  obtain ⟨b, hb⟩ := hz.1 (Q.κ 1 k₀)
  obtain ⟨j, hj⟩ := block_surj Q 1 k₀ b
  have hi' : z (Q.v 0 ⟨k₀, i⟩) ≠ 0 := by rw [hi]; exact ha
  have hj' : z (Q.v 1 ⟨k₀, j⟩) ≠ 0 := by rw [hj]; exact hb
  have hk : ∀ k : ι k₀, z (Q.v 1 ⟨k₀, k⟩) = z (Q.v 1 ⟨k₀, i⟩) / z (Q.v 0 ⟨k₀, i⟩) * z (Q.v 0 ⟨k₀, k⟩) := by
    intro k
    have h := hmin i k
    field_simp
    linear_combination h
  refine ⟨z (Q.v 1 ⟨k₀, i⟩) / z (Q.v 0 ⟨k₀, i⟩), fun h0 => hj' ?_, hk⟩
  rw [hk j, h0, zero_mul]
end PositivityTheory.Xgp.sq_diag
