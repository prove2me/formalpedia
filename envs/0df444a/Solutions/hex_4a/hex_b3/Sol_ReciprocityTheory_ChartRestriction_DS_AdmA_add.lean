-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.AdmA.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:08:59.041062+00:00
-- url     : https://prove2.me/submissions/31cc3d48-7812-4c61-8f7c-24054a170050

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
namespace AdmA
theorem _root_.solution {U : Set (Matrix (Fin n) (Fin n) ℂ)} {α β : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hα : AdmA ε U α) (hβ : AdmA ε U β) : AdmA ε U (α + β) := by
  obtain ⟨h1, h2, h3, h4⟩ := hα
  obtain ⟨k1, k2, k3, k4⟩ := hβ
  refine ⟨h1.add k1, h2.add k2, ?_, fun k hk g => ?_⟩
  · have ht : tsupport (α + β) ⊆ tsupport α ∪ tsupport β := by
      first
      | exact tsupport_add α β
      | exact closure_minimal ((Function.support_add α β).trans
          (Set.union_subset_union (subset_tsupport α) (subset_tsupport β)))
          ((isClosed_tsupport α).union (isClosed_tsupport β))
    exact ht.trans (Set.union_subset h3 k3)
  · show α (k * g * star k) + β (k * g * star k) = α g + β g
    rw [h4 k hk g, k4 k hk g]
end AdmA
end ReciprocityTheory.ChartRestriction.DS
