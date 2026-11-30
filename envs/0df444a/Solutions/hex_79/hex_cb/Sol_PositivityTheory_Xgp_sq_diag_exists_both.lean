-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_diag.exists_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:45:54.551371+00:00
-- url     : https://prove2.me/submissions/4767b1ae-49eb-4ae2-a1fb-b7220575936c

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_f8.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagPull
import Definitions.hex_77.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDiag
import Theorems.hex_81.hex_9f.Thm_PositivityTheory_Xgp_sq_diag_exists_notMem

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
theorem _root_.solution {W : Ideal (MRing Q.ιW)} (hW : W.IsPrime) (hΔW : Q.Δ ≤ W) (hr : IsRelevant W) :
    ∃ i : ι k₀, (X (Q.v 0 ⟨k₀, i⟩) : MRing Q.ιW) ∉ W ∧ (X (Q.v 1 ⟨k₀, i⟩) : MRing Q.ιW) ∉ W := by
  obtain ⟨i, hi⟩ := exists_notMem Q 0 hr
  obtain ⟨i', hi'⟩ := exists_notMem Q 1 hr
  have hd := hΔW (Q.diag i i')
  have hprod : (X (Q.v 0 ⟨k₀, i⟩) : MRing Q.ιW) * X (Q.v 1 ⟨k₀, i'⟩) ∉ W :=
    fun h => (hW.mem_or_mem h).elim hi hi'
  have h2 : (X (Q.v 0 ⟨k₀, i'⟩) : MRing Q.ιW) * X (Q.v 1 ⟨k₀, i⟩) ∉ W := fun h => hprod (by
    have := W.add_mem hd h
    simpa using this)
  exact ⟨i', fun h => h2 (W.mul_mem_right _ h), hi'⟩
end PositivityTheory.Xgp.sq_diag
