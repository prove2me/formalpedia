-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.eqOn
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:05:52.193655+00:00
-- url     : https://prove2.me/submissions/1d263f76-5ad9-4bd0-aa64-2841e141d65f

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
import Theorems.hex_63.hex_6c.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_parallelAt_iff_chart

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

variable (M : LorentzMetricC2 E) {x : E}













variable [FiniteDimensional ℝ E]



















private theorem differentiableAt_Γ (hx : x ∈ M.U) : DifferentiableAt ℝ M.Γ x :=
  (M.contDiffAt_Γ hx).differentiableAt (by simp)

private theorem continuousAt_Γ (hx : x ∈ M.U) : ContinuousAt M.Γ x :=
  (M.differentiableAt_Γ hx).continuousAt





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























private theorem pref_rep {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X} {V : ℝ → E}
    {t : ℝ} (ht : γ t ∈ e.source) : pref e γ (rep e γ V) t = V t :=
  trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t)





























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

open ContinuousLinearMap Filter Topology Set Manifold



section Glue





variable {α β : Type*}



end Glue



private theorem linear_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → F →L[ℝ] F} {t₀ : ℝ} (hA : ContinuousAt A t₀) {α β : ℝ → F}
    (hα : ∀ᶠ t in 𝓝 t₀, HasDerivAt α (A t (α t)) t)
    (hβ : ∀ᶠ t in 𝓝 t₀, HasDerivAt β (A t (β t)) t) (h0 : α t₀ = β t₀) : α =ᶠ[𝓝 t₀] β := by
  have hb : ∀ᶠ t in 𝓝 t₀, ‖A t‖₊ ≤ ‖A t₀‖₊ + 1 := by
    exact (hA.nnnorm.eventually (eventually_lt_nhds (lt_add_one _))).mono fun t ht => ht.le
  refine ODE_solution_unique_of_eventually (v := fun t x => A t x) (s := fun _ => univ)
    (K := ‖A t₀‖₊ + 1) (hb.mono fun t ht => ((A t).lipschitz.weaken ht).lipschitzOnWith)
    (hα.mono fun t ht => ⟨ht, mem_univ _⟩) (hβ.mono fun t ht => ⟨ht, mem_univ _⟩) h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}













end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]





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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)





















































/-- **Uniqueness of parallel fields** along a space-time geodesic, on any connected open
subinterval (not assumed inside one chart). -/
private theorem IsParallelAlong.__p2m_sourceProof_724410e2ce7d56b4 {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {V W : ℝ → E}
    (hV : S.IsParallelAlong γ V K) (hW : S.IsParallelAlong γ W K) {s : ℝ} (hs : s ∈ K)
    (h0 : V s = W s) : EqOn V W K := by
  refine subset_of_open_closed (A := {r | V r = W r}) hKc ?_ ?_ hs h0
  · intro r hr hVW
    have hc := chart_mem_atlas E (γ r)
    have hrc := mem_chart_source E (γ r)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hKo hr (hγ.continuousAt S (hKI hr)) hrc
    have hrL : r ∈ Ioo (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
    have hd : ∀ r' ∈ Ioo (r - ε) (r + ε), CurveDiffAt (E := E) γ r' := fun r' hr' =>
      hγ.curveDiffAt S (hKI (hsub hr'))
    have hg := hγ.chart_Ioo S hc hε (hsub.trans hKI) hse
    have hγc : ContinuousAt (fun s => chartAt E (γ r) (γ s)) r :=
      (hg.hasDerivAt r hrL).continuousAt
    have hΓc : ContinuousAt (fun r' => (S.metric _ hc).Γ (chartAt E (γ r) (γ r'))) r :=
      ContinuousAt.comp (g := (S.metric _ hc).Γ) (f := fun s => chartAt E (γ r) (γ s)) (x := r)
        ((S.metric _ hc).continuousAt_Γ (hg.mem_U r hrL)) hγc
    have heq := linear_eventuallyEq (A := fun r' => -(S.metric _ hc).Γ (chartAt E (γ r) (γ r'))
        (deriv (fun s => chartAt E (γ r) (γ s)) r'))
      (α := rep (chartAt E (γ r)) γ V) (β := rep (chartAt E (γ r)) γ W)
      (hΓc.clm_apply (hg.hasDerivAt_deriv r hrL).continuousAt).neg
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hrL) fun r' hr' =>
        (S.parallelAt_iff_chart (hd r' hr') hc (hse r' hr')).1 (hV r' (hsub hr')))
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hrL) fun r' hr' =>
        (S.parallelAt_iff_chart (hd r' hr') hc (hse r' hr')).1 (hW r' (hsub hr')))
      (by simp only [rep]; rw [show V r = W r from hVW])
    filter_upwards [heq, isOpen_Ioo.mem_nhds hrL] with r' h' hr'
    rw [← pref_rep hc (hse r' hr') (V := V), ← pref_rep hc (hse r' hr') (V := W)]
    simp only [pref, h']
  · intro r hr hfreq
    have hrc := mem_chart_source E (γ r)
    have := tendsto_nhds_unique_of_frequently_eq (hV r hr).1.continuousAt
      (hW r hr).1.continuousAt
      (hfreq.mono fun r' hr' => by simp only [rep]; rw [show V r' = W r' from hr'])
    simpa [rep, trD_self hrc] using this































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.__p2m_sourceProof_724410e2ce7d56b4) := @SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.__p2m_sourceProof_724410e2ce7d56b4
