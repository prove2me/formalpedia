-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:43:11.736097+00:00
-- url     : https://prove2.me/submissions/7042d455-0c83-44c9-ad09-97368c3145fa

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_27.hex_9d.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_covDA_vel
import Theorems.hex_97.hex_9b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_parallel_vel
import Theorems.hex_33.hex_e9.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_auxEnergyProps
import Theorems.hex_0d.hex_23.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_uniform
import Theorems.hex_c0.hex_05.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c1Along_of_parallel
import Theorems.hex_fd.hex_92.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isSpacetimeGeodesic_const
import Theorems.hex_3f.hex_ad.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_piece_timelike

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
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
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
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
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
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- **Product rule along a curve** (metric compatibility). -/
private theorem hasDerivAt_g_along {γ V W : ℝ → E} {t : ℝ} (hγU : γ t ∈ M.U)
    (hγ : DifferentiableAt ℝ γ t) (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => M.g (γ s) (V s) (W s))
      (M.g (γ t) (M.covD γ V t) (W t) + M.g (γ t) (V t) (M.covD γ W t)) t := by
  have hg : HasDerivAt (fun s => M.g (γ s)) (fderiv ℝ M.g (γ t) (deriv γ t)) t :=
    (M.differentiableAt_g hγU).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h := (hg.clm_apply hV.hasDerivAt).clm_apply hW.hasDerivAt
  refine h.congr_deriv ?_
  simp only [covD, map_add, _root_.add_apply]
  rw [M.compat hγU]
  ring



variable {M}





variable (M)







variable {M}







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

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

























private theorem rep_chartAt {γ : ℝ → X} {V : ℝ → E} {t : ℝ} :
    rep (chartAt E (γ t)) γ V t = V t := by
  simp [rep, trD_self (mem_chart_source E (γ t))]



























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







/-- **Representative independence of the pairing.** -/
private theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)







/-- The pairing along `γ` near `t`, written in one fixed chart. -/
private theorem gA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W =ᶠ[𝓝 t] fun s => (S.metric e he).g (e (γ s)) (rep e γ V s) (rep e γ W s) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  exact S.gA_chart he hs





/-- **Product rule along `γ`**: `(g(V,W))' = g(D_tV,W) + g(V,D_tW)`. -/
private theorem hasDerivAt_gA {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : AlongDiffAt γ V t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t := by
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
  have h := (S.metric _ hc).hasDerivAt_g_along (γ := fun s => chartAt E (γ t) (γ s))
    (S.metric_mem_U hc htc) hγ.2 hV hW
  have h' := h.congr_of_eventuallyEq (S.gA_eventuallyEq hγ.1 hc htc)
  rw [rep_chartAt, rep_chartAt] at h'
  exact h'































































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)












/-- **Zero initial velocity**: the radial curve is constant for every `s`. -/
private theorem radialVar_of_zero {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (h : V t = 0) (s : ℝ) :
    S.radialVar γ V s t = γ t ∧ s ∈ S.radialDom γ V t := by
  obtain ⟨-, -, -, -, huniq⟩ := S.maxGeo_spec (γ t) (V t) 0
  have hvel : vel (E := E) (fun _ : ℝ => γ t) 0 = V t := by
    rw [h]; simp only [vel]; exact deriv_const _ _
  obtain ⟨hsub, heq⟩ := huniq (fun _ => γ t) univ (S.isSpacetimeGeodesic_const (γ t))
    (mem_univ _) rfl hvel
  exact ⟨(heq (mem_univ s)).symm, hsub (mem_univ s)⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem gA_comm (σ : ℝ → X) (A B : ℝ → E) (s : ℝ) : S.gA σ A B s = S.gA σ B A s :=
  (S.met (σ s)).symm (S.met_mem_U (σ s)) (A s) (B s)

variable (S)







end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}









end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)



variable {S} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem hasDerivAt_gA_V_vel (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t : ℝ}
    (htI : t ∈ I) : HasDerivAt (S.gA γ V (vel γ)) (S.gA γ (S.covDA γ V) (vel γ) t) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S htI) ((hV t htI).differentiableAt (by norm_num))
    ((hγ.parallel_vel S t htI).1)
  have h0 : S.gA γ V (S.covDA γ (vel γ)) t = 0 := by
    show (S.met (γ t)).g _ (V t) (S.covDA γ (vel γ) t) = 0
    rw [hγ.covDA_vel S htI, map_zero]
  rw [h0, add_zero] at h
  exact h

variable (S)





end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}



end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}



/-- `C¹` from a derivative formula with continuous right-hand side on an open interval. -/
private theorem contDiffAt_of_hasDerivAt_on {f f' : ℝ → E} {K : Set ℝ} (hK : IsOpen K) {t : ℝ}
    (ht : t ∈ K) (hd : ∀ s ∈ K, HasDerivAt f (f' s) s) (hc : ContinuousOn f' K) :
    ContDiffAt ℝ 1 f t := by
  have hder : EqOn (deriv f) f' K := fun s hs => (hd s hs).deriv
  have hC : ContDiffOn ℝ 1 f K := by
    have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (f := f) (n := 0) hK).2
      ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (hc.congr hder)⟩
    simpa using this
  exact hC.contDiffAt (hK.mem_nhds ht)











end LorentzSpacetimeC2








end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_fsmul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (f : ℝ → ℝ) (V : ℝ → E) :
    rep e γ (fun t => f t • V t) = fun t => f t • rep e γ V t :=
  funext fun s => by simp only [rep, map_smul]













namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

/-- Product rule for the actual covariant derivative with a scalar function. -/
private theorem covDA_fsmul {f : ℝ → ℝ} {V : ℝ → E} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hV : AlongDiffAt γ V t) :
    S.covDA γ (fun r => f r • V r) t = deriv f t • V t + f t • S.covDA γ V t := by
  simp only [covDA, LorentzMetricC2.covD, rep_fsmul]
  rw [(hf.hasDerivAt.fun_smul (show DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t from hV).hasDerivAt).deriv,
    rep_chartAt, map_smul, smul_add]
  abel

















end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

private theorem uIcc_subset_of_preconnected {I : Set ℝ} (hI : IsPreconnected I) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) : uIcc x y ⊆ I := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]; exact hI.Icc_subset hx hy
  · rw [uIcc_of_ge h]; exact hI.Icc_subset hy hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Prim

variable {S} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}

private theorem indexDensity_continuousAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    {t : ℝ} (ht : t ∈ I) : ContinuousAt (S.indexDensity γ V) t := by
  have hsub : Icc t t ⊆ I := by rw [Icc_self]; exact singleton_subset_iff.2 ht
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.aux_uniform hγ hV hV (le_refl t) hsub
  have hE := S.auxEnergyProps hγ hV hV hη hLR hbox
  have hbo : IsOpen (Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R)) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hmem : (((0 : ℝ), ((0 : ℝ), t)) : ℝ × ℝ × ℝ) ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R) :=
    ⟨⟨by linarith, hη⟩, ⟨by linarith, hη⟩, hLa, hbR⟩
  have hc := (hE.2.2.2.2.2 _ hmem).continuousAt (hbo.mem_nhds hmem)
  have hc2 : ContinuousAt (fun t' => 2 * SG23Spec.gSecond S γ (auxField V V 0) 0 t') t :=
    hc.comp (f := fun t' : ℝ => (((0 : ℝ), ((0 : ℝ), t')) : ℝ × ℝ × ℝ))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hev : (fun t' => 2 * SG23Spec.gSecond S γ (auxField V V 0) 0 t') =ᶠ[𝓝 t]
      fun t' => 2 * S.indexDensity γ V t' := by
    filter_upwards [Ioo_mem_nhds hLa hbR] with t' ht'
    exact hE.2.2.1 t' ht'
  refine ((hc2.congr hev).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun t' => ?_)
  dsimp only
  ring

private theorem indexDensity_continuousOn (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) :
    ContinuousOn (S.indexDensity γ V) I :=
  fun _ ht => (S.indexDensity_continuousAt hγ hV ht).continuousWithinAt

private theorem corrPrim_hasDerivAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (c H : ℝ)
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) :
    HasDerivAt (S.corrPrim γ V c H τ) (c - S.indexDensity γ V t) t := by
  have hcont : ContinuousOn (fun r => c - S.indexDensity γ V r) I :=
    continuousOn_const.sub (S.indexDensity_continuousOn hγ hV)
  have hint : IntervalIntegrable (fun r => c - S.indexDensity γ V r) volume τ t :=
    (hcont.mono (uIcc_subset_of_preconnected hγ.2.1 hτ ht)).intervalIntegrable
  have hmeas := hcont.stronglyMeasurableAtFilter (μ := volume) hγ.1 t ht
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (hγ.1.mem_nhds ht))).const_add H

private theorem corrPrim_contDiffAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (c H : ℝ)
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) : ContDiffAt ℝ 1 (S.corrPrim γ V c H τ) t :=
  contDiffAt_of_hasDerivAt_on hγ.1 ht (fun _ hs => S.corrPrim_hasDerivAt hγ hV c H hτ hs)
    (continuousOn_const.sub (S.indexDensity_continuousOn hγ hV))

private theorem integral_c_sub (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (c : ℝ)
    {α β : ℝ} (hα : α ∈ I) (hβ : β ∈ I) :
    ∫ r in α..β, (c - S.indexDensity γ V r) = (β - α) * c - S.indexForm γ V α β := by
  have hq : IntervalIntegrable (S.indexDensity γ V) volume α β :=
    ((S.indexDensity_continuousOn hγ hV).mono
      (uIcc_subset_of_preconnected hγ.2.1 hα hβ)).intervalIntegrable
  rw [intervalIntegral.integral_sub intervalIntegrable_const hq, intervalIntegral.integral_const,
    smul_eq_mul]
  rfl

private theorem c1Along_corrField (hγ : S.IsSpacetimeGeodesic γ I) {L : ℝ → E}
    (hL : S.IsParallelAlong γ L I) {h : ℝ → ℝ} (hh : ∀ t ∈ I, ContDiffAt ℝ 1 h t) :
    C1Along γ (corrField L h) I := fun t ht => by
  have hLc := S.c1Along_of_parallel hγ hL t ht
  show ContDiffAt ℝ 1 (rep (chartAt E (γ t)) γ (fun r => (-(h r)) • L r)) t
  rw [rep_fsmul]
  exact (hh t ht).neg.smul hLc

private theorem gA_covDA_corrField {L : ℝ → E} (hL : S.IsParallelAlong γ L I)
    (hLg : ∀ t ∈ I, S.gA γ (vel γ) L t = -1) {h : ℝ → ℝ} {t d : ℝ} (ht : t ∈ I)
    (hd : HasDerivAt h d t) : S.gA γ (S.covDA γ (corrField L h)) (vel γ) t = d := by
  have hLd : AlongDiffAt γ L t := (hL t ht).1
  have hcov : S.covDA γ (corrField L h) t =
      deriv (fun r => -(h r)) t • L t + (-(h t)) • S.covDA γ L t :=
    S.covDA_fsmul (f := fun r => -(h r)) hd.differentiableAt.neg hLd
  rw [(hL t ht).2, smul_zero, add_zero, hd.fun_neg.deriv] at hcov

  have hsym : S.gA γ L (vel γ) t = -1 := by rw [S.gA_comm]; exact hLg t ht
  simp only [gA] at hsym ⊢
  rw [hcov, map_smul, _root_.smul_apply, smul_eq_mul, hsym]
  ring

private theorem gA_covDA_vel_of_orth (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (horth : ∀ t ∈ I, S.gA γ V (vel γ) t = 0) {t : ℝ} (ht : t ∈ I) :
    S.gA γ (S.covDA γ V) (vel γ) t = 0 := by
  have h1 := S.hasDerivAt_gA_V_vel hγ hV ht
  have h2 : HasDerivAt (S.gA γ V (vel γ)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hγ.1.mem_nhds ht] with r hr
    exact horth r hr
  exact h1.unique h2



end Prim

section Piece

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E}



end Piece

/-- **§4 negative broken index ⇒ actual corrected connection** (`NullCorrectionBridge`). -/
private theorem __p2m_sourceProof_49fe38d7127bda59 : SG25Spec.NullCorrectionBridge (E := E) (X := X) := by
  intro S γ I V₀ V₁ V₂ L a m₁ m₂ b hγ hab habI ham₁ hm₁₂ hm₂b hnull hne hfut hV₀ hV₁ hV₂
    ho₀ ho₁ ho₂ hV0a hV01 hV12 hV2b hneg hL hLg
  have haI : a ∈ I := habI ⟨le_rfl, hab.le⟩
  have hm₁I : m₁ ∈ I := habI ⟨ham₁, hm₁₂.trans hm₂b⟩
  have hm₂I : m₂ ∈ I := habI ⟨ham₁.trans hm₁₂, hm₂b⟩
  have hbI : b ∈ I := habI ⟨hab.le, le_rfl⟩
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hc : (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) < 0 := div_neg_of_neg_of_pos hneg (sub_pos.2 hab)
  have hd0 : ∀ t ∈ I, HasDerivAt (S.corrH0 γ V₀ V₁ V₂ a m₁ m₂ b) ((S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₀ t) t :=
    fun t ht => S.corrPrim_hasDerivAt hγ hV₀ _ 0 haI ht
  have hd1 : ∀ t ∈ I, HasDerivAt (S.corrH1 γ V₀ V₁ V₂ a m₁ m₂ b) ((S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₁ t) t :=
    fun t ht => S.corrPrim_hasDerivAt hγ hV₁ _ _ hm₁I ht
  have hd2 : ∀ t ∈ I, HasDerivAt (S.corrH2 γ V₀ V₁ V₂ a m₁ m₂ b) ((S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₂ t) t :=
    fun t ht => S.corrPrim_hasDerivAt hγ hV₂ _ _ hm₂I ht
  have hC0 : C1Along γ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) I :=
    S.c1Along_corrField hγ hL fun t ht => S.corrPrim_contDiffAt hγ hV₀ _ 0 haI ht
  have hC1 : C1Along γ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) I :=
    S.c1Along_corrField hγ hL fun t ht => S.corrPrim_contDiffAt hγ hV₁ _ _ hm₁I ht
  have hC2 : C1Along γ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) I :=
    S.c1Along_corrField hγ hL fun t ht => S.corrPrim_contDiffAt hγ hV₂ _ _ hm₂I ht
  have hg0 : ∀ t ∈ I, S.gA γ (S.covDA γ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₀ t :=
    fun t ht => S.gA_covDA_corrField hL hLg ht (hd0 t ht)
  have hg1 : ∀ t ∈ I, S.gA γ (S.covDA γ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₁ t :=
    fun t ht => S.gA_covDA_corrField hL hLg ht (hd1 t ht)
  have hg2 : ∀ t ∈ I, S.gA γ (S.covDA γ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) - S.indexDensity γ V₂ t :=
    fun t ht => S.gA_covDA_corrField hL hLg ht (hd2 t ht)
  have hQ0 : ∀ t ∈ I, S.corrDensity γ V₀ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) := fun t ht => by
    simp only [corrDensity]; rw [hg0 t ht]; ring
  have hQ1 : ∀ t ∈ I, S.corrDensity γ V₁ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) := fun t ht => by
    simp only [corrDensity]; rw [hg1 t ht]; ring
  have hQ2 : ∀ t ∈ I, S.corrDensity γ V₂ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) t = (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) := fun t ht => by
    simp only [corrDensity]; rw [hg2 t ht]; ring
  have hZ0a : (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) a = 0 := by
    simp only [corrZ0, corrField, corrH0, corrPrim, intervalIntegral.integral_same, add_zero,
      neg_zero, zero_smul]
  have hZ01 : (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) m₁ = (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) m₁ := by
    simp only [corrZ0, corrZ1, corrField, corrH1, corrPrim, intervalIntegral.integral_same,
      add_zero]
  have hZ12 : (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) m₂ = (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) m₂ := by
    simp only [corrZ1, corrZ2, corrField, corrH2, corrPrim, intervalIntegral.integral_same,
      add_zero]
  have hsum : (S.corrH2 γ V₀ V₁ V₂ a m₁ m₂ b) b = 0 := by
    simp only [corrH2, corrH1, corrH0, corrPrim]
    rw [S.integral_c_sub hγ hV₀ _ haI hm₁I, S.integral_c_sub hγ hV₁ _ hm₁I hm₂I,
      S.integral_c_sub hγ hV₂ _ hm₂I hbI]
    simp only [corrSlope]
    field_simp
    ring
  have hZ2b : (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) b = 0 := by
    simp only [corrZ2, corrField]
    rw [hsum, neg_zero, zero_smul]
  have sub0 : Icc a m₁ ⊆ Icc a b := Icc_subset_Icc le_rfl (hm₁₂.trans hm₂b)
  have sub1 : Icc m₁ m₂ ⊆ Icc a b := Icc_subset_Icc ham₁ hm₂b
  have sub2 : Icc m₂ b ⊆ Icc a b := Icc_subset_Icc (ham₁.trans hm₁₂) le_rfl
  obtain ⟨δ₀, hδ₀, hP0⟩ := S.piece_timelike hγ ham₁ (sub0.trans habI) hV₀ hC0
    (fun t ht => hnull t (sub0 ht)) (fun t ht => hne t (sub0 ht)) (fun t ht => hfut t (sub0 ht))
    (fun t ht => S.gA_covDA_vel_of_orth hγ hV₀ ho₀ (habI (sub0 ht)))
    (fun t ht => hQ0 t (habI (sub0 ht))) hc
  obtain ⟨δ₁, hδ₁, hP1⟩ := S.piece_timelike hγ hm₁₂ (sub1.trans habI) hV₁ hC1
    (fun t ht => hnull t (sub1 ht)) (fun t ht => hne t (sub1 ht)) (fun t ht => hfut t (sub1 ht))
    (fun t ht => S.gA_covDA_vel_of_orth hγ hV₁ ho₁ (habI (sub1 ht)))
    (fun t ht => hQ1 t (habI (sub1 ht))) hc
  obtain ⟨δ₂, hδ₂, hP2⟩ := S.piece_timelike hγ hm₂b (sub2.trans habI) hV₂ hC2
    (fun t ht => hnull t (sub2 ht)) (fun t ht => hne t (sub2 ht)) (fun t ht => hfut t (sub2 ht))
    (fun t ht => S.gA_covDA_vel_of_orth hγ hV₂ ho₂ (habI (sub2 ht)))
    (fun t ht => hQ2 t (habI (sub2 ht))) hc
  refine ⟨hc, fun t ht => ⟨hd0 t ht, hd1 t ht, hd2 t ht⟩, hC0, hC1, hC2,
    fun t ht => ⟨hg0 t ht, hg1 t ht, hg2 t ht⟩, fun t ht => ⟨hQ0 t ht, hQ1 t ht, hQ2 t ht⟩,
    hZ0a, hZ01, hZ12, hZ2b, fun s => ⟨?_, ?_, ?_, ?_⟩,
    ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun s hs0 hs => ?_⟩⟩
  · refine (S.radialVar_of_zero (V := fun r => V₀ r + (s / 2) • (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) r) ?_ s).1
    show V₀ a + (s / 2) • (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) a = 0
    rw [hV0a, hZ0a, smul_zero, add_zero]
  · show S.radialVar γ (fun r => V₀ r + (s / 2) • (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) r) s m₁ =
      S.radialVar γ (fun r => V₁ r + (s / 2) • (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) r) s m₁
    simp only [radialVar]
    rw [hV01, hZ01]
  · show S.radialVar γ (fun r => V₁ r + (s / 2) • (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) r) s m₂ =
      S.radialVar γ (fun r => V₂ r + (s / 2) • (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) r) s m₂
    simp only [radialVar]
    rw [hV12, hZ12]
  · refine (S.radialVar_of_zero (V := fun r => V₂ r + (s / 2) • (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) r) ?_ s).1
    show V₂ b + (s / 2) • (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) b = 0
    rw [hV2b, hZ2b, smul_zero, add_zero]
  · have h0 := hP0 s hs0 (lt_of_lt_of_le hs (min_le_left _ _))
    have h1 := hP1 s hs0 (lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := hP2 s hs0 (lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨h0.1, h1.1, h2.1, h0.2, h1.2, h2.2⟩



end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_49fe38d7127bda59) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_49fe38d7127bda59
