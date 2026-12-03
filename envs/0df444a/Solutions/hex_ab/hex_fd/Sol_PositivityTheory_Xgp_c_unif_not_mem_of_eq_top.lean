-- Prove2me | solution 1 for PositivityTheory.Xgp.c_unif.not_mem_of_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T04:04:55.3097+00:00
-- url     : https://prove2.me/submissions/c3fa4019-062a-43cb-bf56-c55d22e26b2c

import Mathlib
import Definitions.hex_90.hex_7b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticAtFlagPt
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_NotMemOfEqTop
import Theorems.hex_b9.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_not_mem_mcPts_top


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_unif
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ} {BM : BaseMetric M n}
namespace PositivityTheory.Xgp.c_unif
theorem _root_.solution {J : Ideal (MRing ι)} (hJ : J = ⊤) (z : (Σ k, ι k) → ℂ) : z ∉ mcPts J := by
  subst hJ
  exact Proj.not_mem_mcPts_top z
end PositivityTheory.Xgp.c_unif
