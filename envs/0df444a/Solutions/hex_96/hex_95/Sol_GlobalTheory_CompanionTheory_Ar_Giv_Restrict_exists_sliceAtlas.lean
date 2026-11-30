-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.exists_sliceAtlas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:38.673132+00:00
-- url     : https://prove2.me/submissions/c5cb2a23-8ffe-41f0-a7e8-1cc0edd96c50

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_b9.hex_ae.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_slice_holo
import Theorems.hex_45.hex_2a.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_slice_trans
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} (A : FinHolAtlas (e + 1) X) (S : Set X) [CompactSpace S]
    (key : ∀ p : S, ∃ (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (i : Fin (e + 1)),
      IsCompatChart A ψ ∧ p.1 ∈ ψ.source ∧ ∀ y ∈ ψ.source, y ∈ S ↔ ψ y i = 0) :
    ∃ B : FinHolAtlas e S, HoloMap B A Subtype.val ∧
      ∀ j, ∃ (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (i : Fin (e + 1))
        (hS : ∀ y ∈ ψ.source, y ∈ S ↔ ψ y i = 0) (w : S),
        IsCompatChart A ψ ∧ B.chart j = sliceChart ψ i S hS w := by
  choose ψ i hc hp hS using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : S => (sliceChart (ψ p) (i p) S (hS p) p).source)
    (fun p => (sliceChart (ψ p) (i p) S (hS p) p).open_source)
    (fun w _ => mem_iUnion.2 ⟨w, hp w⟩)
  let f : Fin t.card → S := fun j => (t.equivFin.symm j).1
  refine ⟨⟨t.card, fun j => sliceChart (ψ (f j)) (i (f j)) S (hS (f j)) (f j), ?_, ?_⟩,
    ⟨continuous_subtype_val, fun j k' => slice_holo A S (hS (f j)) (f j) (hc (f j)) k'⟩,
    fun j => ⟨ψ (f j), i (f j), hS (f j), f j, hc (f j), rfl⟩⟩
  · intro w
    obtain ⟨p, hpt, hw⟩ := mem_iUnion₂.1 (ht (mem_univ w))
    refine ⟨t.equivFin ⟨p, hpt⟩, ?_⟩
    simpa [f] using hw
  · intro j j'
    exact slice_trans A S (hS (f j)) (hS (f j')) (f j) (f j') (hc (f j)) (hc (f j'))
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
