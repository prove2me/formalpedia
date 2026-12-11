-- Prove2me | solution 1 for SingularityLab.Scalar.antitoneOn_of_within
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:30:12.249651+00:00
-- url     : https://prove2.me/submissions/9385549b-eca9-4fc5-9ea6-511a77c76e05

import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Scalar
end SingularityLab.Scalar

section




namespace SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral

section LocalBudget

variable {W W' W'' a : ℝ → ℝ} {t₀ t₁ κ : ℝ}



/-- `W` is antitone on `[t₀, τ] ⊆ [t₀,t₁]` if `W' ≤ 0` on the open interval `(t₀, τ)`. -/
private theorem __p2m_sourceProof_39491ad590ecd95f {τ : ℝ} (hτ : τ ≤ t₁)
    (hW : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W (W' t) (Icc t₀ t₁) t)
    (hneg : ∀ t ∈ Ioo t₀ τ, W' t ≤ 0) : AntitoneOn W (Icc t₀ τ) := by
  have hsub : Icc t₀ τ ⊆ Icc t₀ t₁ := Icc_subset_Icc le_rfl hτ
  have hint : ∀ t ∈ Ioo t₀ τ, HasDerivAt W (W' t) t := fun t ht =>
    (hW t ⟨ht.1.le, ht.2.le.trans hτ⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hτ))
  refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ τ)
    (fun t ht => ((hW t (hsub ht)).continuousWithinAt).mono hsub) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hint t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hint t ht).deriv]
    exact hneg t ht





end LocalBudget

end SingularityLab.Scalar

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Scalar.__p2m_sourceProof_39491ad590ecd95f) := @SingularityLab.Scalar.__p2m_sourceProof_39491ad590ecd95f
