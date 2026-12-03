-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.ideal_ptOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:00:44.177353+00:00
-- url     : https://prove2.me/submissions/f4eac8f2-c6ca-4a68-83dd-de861f000f44

import Mathlib
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Theorems.hex_22.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_GenIdeal_exists_scale
import Theorems.hex_8f.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_GenIdeal_mCoordIdeal_eq
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_ImgBase_mCoordIdeal_eq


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {L : Type} [Field L]
open GenIdeal
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution (M : FlagModel y Ψ N j) (ψ : M.Ω →+* L) (G : Ψ → Matrix (Fin N) (Fin N) L) (hG : IsGenLow ψ j G) :
    mCoordIdeal (ptOf M ψ G) = mCoordIdeal y := by
  obtain ⟨B, hB, hind⟩ := M.g_indep
  let ev : MvPolynomial (LowIdx Ψ N j) M.Ω →ₐ[M.Ω] Φ := aeval fun q => (M.g q.1.1 * B q.1.1) q.1.2.1 q.1.2.2
  obtain ⟨c, hc, hz⟩ := exists_scale M ev.toRingHom (algebraMap M.Ω Φ) (fun a => aeval_C _ a) M.g B M.g_block hB
    (fun q => aeval_X _ q) y M.y_base M.y_step
  obtain ⟨c', hc', hz'⟩ := exists_scale M (eval₂Hom ψ fun q : LowIdx Ψ N j => G q.1.1 q.1.2.1 q.1.2.2) ψ
    (fun a => eval₂Hom_C _ _ a) G (fun _ => 1) (fun τ => (hG.1 τ).1)
    (fun τ => ⟨isBlockDiag_one, blockTriangular_one, by rw [mul_one]; exact (hG.1 τ).2⟩)
    (fun q => by rw [mul_one]; exact eval₂Hom_X' _ _ q) (ptOf M ψ G) (ptOf_base M ψ G) (ptOf_step M ψ G)
  rw [mCoordIdeal_eq _ hG.2 _ _ c' hc' hz', mCoordIdeal_eq ev.toRingHom hind _ _ c hc hz]
end PositivityTheory.Xgp.c_sqsys
