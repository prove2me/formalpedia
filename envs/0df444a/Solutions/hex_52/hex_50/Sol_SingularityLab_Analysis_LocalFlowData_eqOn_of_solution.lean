-- Prove2me | solution 1 for SingularityLab.Analysis.LocalFlowData.eqOn_of_solution
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:20:25.589017+00:00
-- url     : https://prove2.me/submissions/76446fc9-df8c-40ec-8f1d-0c6abcde8a58

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Theorems.hex_e4.hex_9b.Thm_SingularityLab_Analysis_LocalFlowData_eventuallyEq_of_solution

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}







private theorem hasDerivAt_alpha (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasDerivAt (α x) (f (α x t)) t :=
  (D.deriv x hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)







/-- **Uniqueness on the whole common open interval.** -/
private theorem __p2m_sourceProof_c3c7b7777b2d387d (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {σ : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (ht₀ : t₀ ∈ J) (hσ0 : σ t₀ = x) (hσ : ∀ t ∈ J, HasDerivAt σ (f (σ t)) t) :
    EqOn σ (α x) (J ∩ Ioo (t₀ - T) (t₀ + T)) := by
  set P := J ∩ Ioo (t₀ - T) (t₀ + T)
  have hPo : IsOpen P := hJ.inter isOpen_Ioo
  have hPc : IsPreconnected P := by
    rw [isPreconnected_iff_ordConnected] at hJc ⊢
    exact hJc.inter ordConnected_Ioo
  have ht₀P : t₀ ∈ P := ⟨ht₀, by constructor <;> linarith [D.hT]⟩
  set u := {t | σ =ᶠ[𝓝 t] α x}
  have hcont : ContinuousOn (fun s => σ s - α x s) P := fun t ht =>
    ((hσ t ht.1).continuousAt.sub (D.hasDerivAt_alpha hx ht.2).continuousAt).continuousWithinAt
  set v := P ∩ (fun s => σ s - α x s) ⁻¹' {0}ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hv : IsOpen v := hcont.isOpen_inter_preimage hPo isOpen_compl_singleton
  have hdisj : Disjoint u v := by
    rw [Set.disjoint_left]
    intro t htu htv
    exact htv.2 (by simp [htu.self_of_nhds])
  have hcover : P ⊆ u ∪ v := by
    intro t ht
    by_cases h : σ t = α x t
    · exact Or.inl (D.eventuallyEq_of_solution hx hJ hσ ht.1 ht.2 h)
    · exact Or.inr ⟨ht, by simpa [sub_eq_zero] using h⟩
  have hne : (P ∩ u).Nonempty :=
    ⟨t₀, ht₀P, D.eventuallyEq_of_solution hx hJ hσ ht₀ ht₀P.2 (by rw [hσ0, D.init x hx])⟩
  have hsub := hPc.subset_left_of_subset_union hu hv hdisj hcover hne
  exact fun t ht => (hsub ht).self_of_nhds

end LocalFlowData



end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_c3c7b7777b2d387d) := @SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_c3c7b7777b2d387d
