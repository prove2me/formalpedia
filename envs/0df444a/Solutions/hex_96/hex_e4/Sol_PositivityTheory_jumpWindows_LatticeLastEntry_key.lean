-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LatticeLastEntry.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:48:54.674919+00:00
-- url     : https://prove2.me/submissions/a8c3c6a7-1d7d-4490-a7de-f339618bb1e3

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
import Theorems.hex_ee.hex_23.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_lastE_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {R : Type} [CommRing R] {a m : ℕ}
namespace PositivityTheory.jumpWindows.LatticeLastEntry
theorem _root_.solution (hS : MirabolicColumnBlock) (hk : m + 1 < a) (χ : AddChar R ℂ) {X : Type} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (GL (Fin a) R) X) (Y : Submodule ℂ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (Λ : X →ₗ[ℂ] ℂ) (hΛ : ∀ x ∈ Y, ∀ y : UnipotentBlockColumnIndex a (m + 1) (m + 1) → R,
      Λ (ρ (blkU y) x) = χ (lastE (m + 1) y) * Λ x)
    (h : GL (Fin a) R) (hh : GlobalTheory (m + 1) h) (x : X) (hx : x ∈ Y) (y : UnipotentBlockColumnIndex a (m + 1) (m + 1) → R) :
    Λ (ρ h (ρ (blkU y) x)) = χ (dotp (rowOf hk h) y) * Λ (ρ h x) := by
  obtain ⟨y', e1, e2⟩ := (hS R a (m + 1)).2.2.2.2.2.2.2 h hh y
  have h1 : ρ h (ρ (blkU y) x) = ρ (blkU y') (ρ h x) := by
    rw [← Module.End.mul_apply, ← map_mul, e1, map_mul, Module.End.mul_apply]
  rw [h1, hΛ _ (hY h x hx) y', lastE_eq hk, e2]
  rfl
end PositivityTheory.jumpWindows.LatticeLastEntry
