-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.null_off_bigCell_resolution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T03:57:19.432245+00:00
-- url     : https://prove2.me/submissions/71d951ad-6ee9-49a8-822e-a2a01d17c589

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_1e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsAnalytic
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricPullbackFamilyStatement
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDenseGoodPointsStatement
import Definitions.hex_4d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticBadLocusNull
import Theorems.hex_1f.hex_2f.Thm_GlobalTheory_T_base_metric_pullback_family
import Theorems.hex_6a.hex_ba.Thm_GlobalTheory_T_flag_analytic_dense_good_points
import Theorems.hex_c4.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pr_holoMap_comp__978497d68d43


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (l : Fin BM.q), IsNull FA.Re.R.A {x | FA.pr (FA.Re.π x) ∈ BM.O l ∧ (FA.pr (FA.Re.π x) ∈ bdry BM.s ∨ ∃ p, FC.plk M (BM.F l) (FC.bvec BM l (FA.pr (FA.Re.π x))) (FA.Re.R.lift x x) p = 0)} := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA l
  exact GlobalTheory.T.base_metric_pullback_family K ι Φ y Ψ N j M n BM _ FA.Re.R.X FA.Re.R.A FA.Re.R.U FA.Re.R.lift
    (FA.pr ∘ FA.Re.π) l (Pr.holoMap_comp' FA.Re.holo FA.pr_holo) (fun x => FA.Re.R.isOpen_U x)
    (fun x => FA.Re.R.mem_U x) (fun x p => FA.Re.R.holo x p)
    (fun x y' hy => FA.Re.R.compat x y' y' ⟨hy, FA.Re.R.mem_U y'⟩)
    (fun x hx V hV hxV => GlobalTheory.T.flag_analytic_dense_good_points K ι Φ y Ψ N j M n d BM FA l x hx V hV hxV)
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
