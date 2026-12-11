-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_local_solvable
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:16:57.259255+00:00
-- url     : https://prove2.me/submissions/5514ebaf-e8b9-496f-95ed-195535977210

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_18.hex_9d.Thm_SingularityLab_Geometry_LorentzMetricC2_exists_jacobi
import Theorems.hex_77.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isJacobiAlong_iff_chart
import Theorems.hex_96.hex_f3.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rep_covDA

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}

/-- `covD` depends only on the eventual germ of the vector field. -/
private theorem covD_congr {γ V₁ V₂ : ℝ → E} {t : ℝ} (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.covD γ V₁ t = M.covD γ V₂ t := by
  simp only [covD, hV.deriv_eq, hV.self_of_nhds]

namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}





















end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]





















private theorem rep_pref {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X} {W : ℝ → E}
    {t : ℝ} (ht : γ t ∈ e.source) : rep e γ (pref e γ W) t = W t :=
  trD_inv he (chart_mem_atlas E (γ t)) ht (mem_chart_source E (γ t)) (W t)































namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)







































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



































variable {M}











/-- Jacobi fields only depend on the field on an open set. -/
private theorem IsJacobiField.congr {γ J J' : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (h : M.IsJacobiField γ J K) (heq : EqOn J J' K) : M.IsJacobiField γ J' K := by
  intro t ht
  have hev : J =ᶠ[𝓝 t] J' := Filter.mem_of_superset (hK.mem_nhds ht) heq
  have hcov : M.covD γ J =ᶠ[𝓝 t] M.covD γ J' := by
    filter_upwards [hev.eventuallyEq_nhds] with s hs
    exact covD_congr hs
  obtain ⟨h1, h2, h3⟩ := h t ht
  refine ⟨h1.congr_of_eventuallyEq hev.symm, h2.congr_of_eventuallyEq hcov.symm, ?_⟩
  rw [← covD_congr hcov, ← hev.self_of_nhds]
  exact h3

private theorem IsJacobiField.mono {γ J : ℝ → E} {K K' : Set ℝ} (h : M.IsJacobiField γ J K)
    (hK : K' ⊆ K) : M.IsJacobiField γ J K' := fun t ht => h t (hK ht)





variable (M)









end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)













































































/-- Local solvability of the Jacobi equation with arbitrary data (chart neighbourhoods). -/
private theorem __p2m_sourceProof_850aae8f791bc938 {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) (t : ℝ)
    (ht : t ∈ I) : ∃ K, IsOpen K ∧ IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧
      ∀ s ∈ K, ∀ b : E × E, ∃ J, (∀ r ∈ K, S.JacobiAt γ J r) ∧ (J s, S.covDA γ J s) = b := by
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
  have hg := hγ.chart_Ioo S hc hε hsub hse
  have hK : Ioo (t - ε / 2) (t + ε / 2) ⊆ Ioo (t - ε) (t + ε) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨Ioo (t - ε / 2) (t + ε / 2), isOpen_Ioo, isPreconnected_Ioo,
    ⟨by linarith, by linarith⟩, hK.trans hsub, fun s hs b => ?_⟩
  obtain ⟨Jc, hJ0, hP0, hJc⟩ := (S.metric _ hc).exists_jacobi hg (c := t - ε / 2)
    (d := t + ε / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (t₀ := s)
    ⟨hs.1.le, hs.2.le⟩ (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b.1)
    (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b.2)
  have hKe : ∀ r ∈ Ioo (t - ε / 2) (t + ε / 2), γ r ∈ (chartAt E (γ t)).source :=
    fun r hr => hse r (hK hr)
  have hrep : EqOn (rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ Jc)) Jc
      (Ioo (t - ε / 2) (t + ε / 2)) := fun r hr => rep_pref hc (hKe r hr)
  have hJac : S.IsJacobiAlong γ (pref (chartAt E (γ t)) γ Jc) (Ioo (t - ε / 2) (t + ε / 2)) :=
    (S.isJacobiAlong_iff_chart hγ isOpen_Ioo (hK.trans hsub) hc hKe).2
      ((hJc.mono Ioo_subset_Icc_self).congr isOpen_Ioo fun r hr => (hrep hr).symm)
  refine ⟨pref (chartAt E (γ t)) γ Jc, hJac, Prod.ext ?_ ?_⟩
  · simp only [pref, hJ0]
    exact trD_inv (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hKe s hs) b.1
  · have hev : rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ Jc) =ᶠ[𝓝 s] Jc :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr => hrep hr
    have h1 := S.rep_covDA (hγ.curveDiffAt S (hsub (hK hs))) (hJac s hs).1.1 hc (hKe s hs)
    rw [LorentzMetricC2.covD_congr hev, hP0] at h1
    exact trD_injective (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hKe s hs) h1







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_850aae8f791bc938) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_850aae8f791bc938
