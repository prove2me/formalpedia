-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.slice_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:04.063105+00:00
-- url     : https://prove2.me/submissions/674be365-e1b2-4d62-a920-7047862d1e4c

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_45.hex_2a.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_slice_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} {A : FinHolAtlas (e + 1) X} {S : Set X} {B : FinHolAtlas e S}
    (hch : ∀ j, ∃ (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (i : Fin (e + 1))
        (hS : ∀ y ∈ ψ.source, y ∈ S ↔ ψ y i = 0) (w : S),
        IsCompatChart A ψ ∧ B.chart j = sliceChart ψ i S hS w)
    {ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)} {i : Fin (e + 1)}
    (hS : ∀ y ∈ ψ.source, y ∈ S ↔ ψ y i = 0) (w : S) (hc : IsCompatChart A ψ) :
    IsCompatChart B (sliceChart ψ i S hS w) := by
  intro j
  obtain ⟨ψ', i', hS', w', hc', hj⟩ := hch j
  rw [hj]
  exact ⟨slice_trans A S hS' hS w' w hc' hc, slice_trans A S hS hS' w w' hc hc'⟩
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
