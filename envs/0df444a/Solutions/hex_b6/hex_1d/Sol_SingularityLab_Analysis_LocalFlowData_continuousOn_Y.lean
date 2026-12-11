-- Prove2me | solution 1 for SingularityLab.Analysis.LocalFlowData.continuousOn_Y
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:22:34.730154+00:00
-- url     : https://prove2.me/submissions/b54f09d5-5a4d-4975-87d1-c7b6f3e39a5e

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Theorems.hex_3f.hex_cf.Thm_SingularityLab_Analysis_LocalFlowData_Y_estimate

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





/-- Joint continuity of the linearization on the closed box. -/
private theorem __p2m_sourceProof_d0db47c60a2e10b6 (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) :
    ContinuousOn (fun p : ℝ × F => Y p.2 p.1) (Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, x⟩ ⟨ht, hx⟩ θ hθ
  obtain ⟨δ, hδ, h⟩ := D.Y_estimate (half_pos hθ)
  have hct : ContinuousWithinAt (Y x) (Icc (t₀ - T) (t₀ + T)) t :=
    (D.Yderiv x hx t ht).continuousWithinAt
  obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 hct (θ / 2) (half_pos hθ)
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  rintro ⟨s, y⟩ ⟨hs, hy⟩ hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  have h1 : ‖Y y s - Y x s‖ ≤ θ / 2 :=
    h x hx y hy (by rw [← dist_eq_norm]; exact lt_of_lt_of_le hd.2 (min_le_left _ _)) s hs
  have h2 : dist (Y x s) (Y x t) < θ / 2 := hη' hs (lt_of_lt_of_le hd.1 (min_le_right _ _))
  calc dist (Y y s) (Y x t) ≤ dist (Y y s) (Y x s) + dist (Y x s) (Y x t) := dist_triangle _ _ _
    _ < θ := by rw [dist_eq_norm (Y y s)]; linarith











end LocalFlowData



end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_d0db47c60a2e10b6) := @SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_d0db47c60a2e10b6
