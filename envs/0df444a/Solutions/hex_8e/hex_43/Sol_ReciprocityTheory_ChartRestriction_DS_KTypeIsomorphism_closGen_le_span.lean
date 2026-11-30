-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.closGen_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:10:23.047801+00:00
-- url     : https://prove2.me/submissions/da422d67-cca7-4997-9b18-8776e5e34525

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_4a.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivA
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_ec.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquiv
import Theorems.hex_de.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_rigid_irred


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
theorem _root_.solution (hgap : StdGap ε lam) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) {ι : Type*} (y : ι → H)
    (hy : ∀ i, y i ∈ closGen E V) (hst : ∀ g ∈ UJset ε, ∀ i, ∃ j, σ g (y i) = y j)
    (hne : ∃ i, y i ≠ 0) :
    closGen E V ≤ (Submodule.span ℂ (Set.range y)).topologicalClosure := by
  have hSc : IsClosed ((Submodule.span ℂ (Set.range y)).topologicalClosure : Set H) :=
    Submodule.isClosed_topologicalClosure _
  have hcl : IsClosed (closGen E V : Set H) := Submodule.isClosed_topologicalClosure _
  have hspan : Submodule.span ℂ (Set.range y) ≤ closGen E V :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hy)
  have hS : (Submodule.span ℂ (Set.range y)).topologicalClosure ≤ closGen E V :=
    Submodule.topologicalClosure_minimal _ hspan hcl
  have hSG : ∀ g ∈ UJset ε, ∀ x ∈ (Submodule.span ℂ (Set.range y)).topologicalClosure,
      σ g x ∈ (Submodule.span ℂ (Set.range y)).topologicalClosure := by
    intro g hg
    have hle : Submodule.span ℂ (Set.range y) ≤
        ((Submodule.span ℂ (Set.range y)).topologicalClosure).comap (σ g : H →ₗ[ℂ] H) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hst g hg i
      show σ g (y i) ∈ (Submodule.span ℂ (Set.range y)).topologicalClosure
      rw [hj]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
    have hc' : IsClosed ((((Submodule.span ℂ (Set.range y)).topologicalClosure).comap
        (σ g : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
      hSc.preimage (σ g).continuous
    exact fun x hx => Submodule.topologicalClosure_minimal _ hle hc' hx
  rcases rigid_irred hgap hσ hD hV hc hVK _ hS hSc hSG with h | h
  · exfalso
    obtain ⟨i, hi⟩ := hne
    have : y i ∈ (Submodule.span ℂ (Set.range y)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [h, Submodule.mem_bot] at this
    exact hi this
  · exact h.symm.le
end ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
