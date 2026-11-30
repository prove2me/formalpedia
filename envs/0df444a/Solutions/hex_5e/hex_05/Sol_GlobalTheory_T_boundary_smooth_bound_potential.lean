-- Prove2me | solution 1 for GlobalTheory.T.boundary_smooth_bound_potential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:25:06.687468+00:00
-- url     : https://prove2.me/submissions/256a4d89-6692-4df2-baee-3fc69cfc3529

import Mathlib
import Definitions.hex_49.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySmoothBoundPotential
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_84.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySmoothBoundPotentialStatement
import Theorems.hex_4d.hex_c9.Thm_GlobalTheory_BdryChart_psh_near_boundary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (L : ReciprocityTheory.AnForm.M.LocPot Y) (s : Y → Y → ℂ) (m : ℕ) (W : Fin m → Set Y), GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.IsBoundary A L s W → ∀ (Θ : ReciprocityTheory.AnForm.M.LocPot Y) (u : Y → ℝ) (C₁ : ℝ), ReciprocityTheory.AnForm.M.IsPotential A Θ → A.SmoothOn (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) u → GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.SumNonnegOn A Θ u (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) → (∀ y ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s, u y ≤ C₁ * Real.log (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.rad L s y)) → ∀ (x : Y) (j : Fin A.n) (z₀ : Fin D → ℂ), z₀ ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.chartPart A j (Θ.U x) → (A.chart j).symm z₀ ∉ GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s → ∃ V : Set (Fin D → ℂ), IsOpen V ∧ z₀ ∈ V ∧ (∃ M : ℝ, ∀ z ∈ V, (A.chart j).symm z ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s → u ((A.chart j).symm z) ≤ M) ∧ ∀ κ : ℝ, ReciprocityTheory.AnForm.A.IsPsh V (fun z => (max (((2 * Θ.φ x ((A.chart j).symm z) : ℝ) : EReal) + GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) u ((A.chart j).symm z)) ((-κ : ℝ) : EReal)).toReal) := by
  first | exact @GlobalTheory.BdryChart.psh_near_boundary | exact GlobalTheory.BdryChart.psh_near_boundary | (intros; apply GlobalTheory.BdryChart.psh_near_boundary <;> assumption)
end _root_.GlobalTheory.T
