-- Prove2me | solution 1 for SingularityLab.Geometry.nullBrokenIndex
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:28:19.876367+00:00
-- url     : https://prove2.me/submissions/48d9ad76-d4e8-4370-8399-6bebb1c09051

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
import Theorems.hex_97.hex_9b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_parallel_vel
import Theorems.hex_70.hex_9f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c1Along_of_jacobi
import Theorems.hex_c0.hex_05.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c1Along_of_parallel
import Theorems.hex_84.hex_16.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energyProps
import Theorems.hex_62.hex_b0.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_indexDensity_add_smul
import Theorems.hex_fd.hex_92.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isSpacetimeGeodesic_const
import Theorems.hex_c4.hex_35.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_nullConjugateScreen
import Theorems.hex_e5.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialFamilyProps
import Theorems.hex_67.hex_f7.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialP_zero
import Theorems.hex_96.hex_b2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_readings_continuousAt
import Theorems.hex_47.hex_42.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_uniform
import Theorems.hex_59.hex_15.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_variation_at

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



private theorem rep_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (c : ℝ) (V : ℝ → E) (t : ℝ) :
    rep e γ (c • V) t = c • rep e γ V t := by
  simp [rep]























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











private theorem rep_smul_fun (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (c : ℝ) (V : ℝ → E) :
    rep e γ (c • V) = c • rep e γ V := funext fun s => rep_smul e γ c V s







private theorem covDA_smul {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (c : ℝ) (hV : AlongDiffAt γ V t) :
    S.covDA γ (c • V) t = c • S.covDA γ V t := by
  simp only [covDA, LorentzMetricC2.covD, rep_smul_fun, Pi.smul_apply, deriv_const_smul c hV,
    map_smul, smul_add]















/-- Parallel transport preserves the pairing on the whole interval. -/
private theorem IsParallelAlong.gA_const {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V W : ℝ → E} (hV : S.IsParallelAlong γ V I) (hW : S.IsParallelAlong γ W I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : S.gA γ V W s = S.gA γ V W t := by
  have hd : ∀ u ∈ I, HasDerivAt (S.gA γ V W) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hV u hu).1 (hW u hu).1
    rwa [show S.gA γ (S.covDA γ V) W u + S.gA γ V (S.covDA γ W) u = 0 by
      simp [gA, (hV u hu).2, (hW u hu).2]] at this
  exact hγ.1.is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hd u hu).deriv)
    hs ht



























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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem radialSlice_zero : S.radialSlice γ V 0 = γ := by
  funext t
  exact (S.maxGeo_spec (γ t) (V t) 0).2.1





variable (S)





/-- **§3 items 4–5** on a common `LocRep` box. -/
private theorem radialJacobiProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialJacobiProps S γ V η L R := by
  refine ⟨fun t ht s hs => ?_, fun t ht => ⟨?_, S.radialP_zero hγ hV hLR hbox hη ht⟩,
    fun e' he' s hs t ht hsrc => (S.radial_variation_at hγ hV hLR hbox hs ht he' hsrc).2,
    fun e' he' p hp hsrc => S.radial_readings_continuousAt hγ hV hη hLR hbox he' hp hsrc⟩
  · exact (S.radial_variation_at hγ hV hLR hbox hs ht (chart_mem_atlas E _)
      (mem_chart_source E _)).1
  · show vel (S.radialSlice γ V 0) t = vel γ t
    rw [radialSlice_zero]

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

/-- **SG-23 §3–§4 main theorem.** -/
private theorem radialSecondVariation : SG23Spec.RadialSecondVariation (E := E) (X := X) := by
  intro S γ I V a b hγ hab habI hV
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.radial_uniform hγ hV hab habI
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  refine ⟨η, L, R, hη, hLa, hbR, Ioo_subset_Icc_self.trans hLR,
    S.radialFamilyProps hγ hV hη hLR hbox, S.radialJacobiProps hγ hV hη hLR hbox, hE,
    fun hVa hVb => ⟨fun s => ⟨(S.radialVar_of_zero hVa s).1, (S.radialVar_of_zero hVb s).1⟩, ?_⟩⟩
  obtain ⟨δ, -, -, -, hftc, -⟩ := hE.2.2.2.2.2.2.2
  rw [hftc]
  simp [LorentzSpacetimeC2.gA, hVa, hVb]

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

private theorem rep_add_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (ε : ℝ) :
    rep e γ (fun t => V t + ε • W t) = fun t => rep e γ V t + ε • rep e γ W t :=
  funext fun s => by simp only [rep, map_add, map_smul]

private theorem c1Along_fsmul {γ : ℝ → X} {I : Set ℝ} {f : ℝ → ℝ} {V : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hV : C1Along γ V I) : C1Along γ (fun t => f t • V t) I := fun t ht => by
  rw [rep_fsmul]
  exact hf.contDiffAt.smul (hV t ht)

private theorem c1Along_add_smul {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E} (hV : C1Along γ V I)
    (hW : C1Along γ W I) (ε : ℝ) : C1Along γ (fun t => V t + ε • W t) I := fun t ht => by
  rw [rep_add_smul]
  exact (hV t ht).add ((hW t ht).const_smul ε)



private theorem C1Along.alongDiffAt {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} (hV : C1Along γ V I) {t : ℝ}
    (ht : t ∈ I) : AlongDiffAt γ V t :=
  (hV t ht).differentiableAt (by norm_num)

private theorem contDiff_conjBump (t₀ t₁ b : ℝ) : ContDiff ℝ 1 (conjBump t₀ t₁ b) := by
  unfold conjBump
  fun_prop

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}





private theorem riemA_smul {W : ℝ → E} {t : ℝ} (ε : ℝ) :
    S.riemA γ (fun r => ε • W r) (vel γ) (vel γ) t = ε • S.riemA γ W (vel γ) (vel γ) t := by
  show (S.met (γ t)).riemOp _ _ _ (ε • W t) = ε • (S.met (γ t)).riemOp _ _ _ (W t)
  rw [map_smul]





private theorem indexDensity_smul {W : ℝ → E} {t : ℝ} (hW : AlongDiffAt γ W t) (ε : ℝ) :
    S.indexDensity γ (fun r => ε • W r) t = ε ^ 2 * S.indexDensity γ W t := by
  have hfun : (fun r => ε • W r) = ε • W := rfl
  have hD : S.covDA γ (fun r => ε • W r) t = ε • S.covDA γ W t := by
    rw [hfun, S.covDA_smul ε hW]
  simp only [indexDensity, gA, hD, S.riemA_smul ε, map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- Integrability of the actual index density (read off the SG-23 general root). -/
private theorem indexDensity_intervalIntegrable (hγ : S.IsSpacetimeGeodesic γ I) {V : ℝ → E}
    (hV : C1Along γ V I) {a b : ℝ} (hab : a < b) (habI : Icc a b ⊆ I) :
    IntervalIntegrable (S.indexDensity γ V) volume a b := by
  obtain ⟨η, L, R, -, -, -, -, -, -, hE, -⟩ := radialSecondVariation S γ I V a b hγ hab habI hV
  exact hE.2.2.2.2.2.1

/-- Integrability of the bilinear density by polarization. -/
private theorem bilinDensity_intervalIntegrable (hγ : S.IsSpacetimeGeodesic γ I) {V W : ℝ → E}
    (hV : C1Along γ V I) (hW : C1Along γ W I) {a b : ℝ} (hab : a < b) (habI : Icc a b ⊆ I) :
    IntervalIntegrable (S.bilinDensity γ V W) volume a b := by
  have h1 := S.indexDensity_intervalIntegrable hγ (c1Along_add_smul hV hW 1) hab habI
  have h2 := S.indexDensity_intervalIntegrable hγ hV hab habI
  have h3 := S.indexDensity_intervalIntegrable hγ hW hab habI
  have h := ((h1.sub h2).sub h3).const_mul (1 / 2)
  refine (intervalIntegrable_congr fun t ht => ?_).1 h
  have htI : t ∈ I := habI (by rw [uIoc_of_le hab.le] at ht; exact Ioc_subset_Icc_self ht)
  have := S.indexDensity_add_smul (hV.alongDiffAt htI) (hW.alongDiffAt htI) 1
  simp only [this]
  ring

/-- `t ↦ g(D_tJ, W)` has derivative the bilinear density (actual Jacobi equation). -/
private theorem hasDerivAt_gA_covDA_jacobi (hγ : S.IsSpacetimeGeodesic γ I) {J W : ℝ → E} {t : ℝ}
    (htI : t ∈ I) (hJ : S.JacobiAt γ J t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ (S.covDA γ J) W) (S.bilinDensity γ J W t) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S htI) hJ.1.2 hW
  have heq := eq_neg_of_add_eq_zero_left hJ.2
  refine h.congr_deriv ?_
  simp only [bilinDensity, gA, heq, map_neg, _root_.neg_apply]
  ring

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

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}





end LorentzSpacetimeC2

open LorentzSpacetimeC2 in
/-- **§5.3 null broken-Jacobi index** (`NullBrokenIndex`). -/
private theorem __p2m_sourceProof_dddec2f55e321967 : SG25Spec.NullBrokenIndex (E := E) (X := X) := by
  intro S γ I t₀ t₁ b J P hγ ht₀ hb h01 h1b hJ hJ0 hP0 hJ1 hv0 hnull0 hP hPt
  have hIcc : Icc t₀ b ⊆ I := hγ.2.1.Icc_subset ht₀ hb
  have ht₁ : t₁ ∈ I := hIcc ⟨h01.le, h1b.le⟩
  obtain ⟨-, horth, hne, -, hα⟩ :=
    nullConjugateScreen S γ I t₀ t₁ J hγ ht₀ ht₁ h01 hJ hJ0 hP0 hJ1 hv0 hnull0
  set α := S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ with hα_def
  set W := conjCorrector P t₀ t₁ b with hW_def
  have hJC := S.c1Along_of_jacobi hγ hJ
  have hPC := S.c1Along_of_parallel hγ hP
  have hWC : C1Along γ W I := c1Along_fsmul (contDiff_conjBump t₀ t₁ b) hPC
  have hv := hγ.parallel_vel S
  -- `g(P, γ') = 0` on `I` (constant along the geodesic, zero at `t₁`)
  have hPv : ∀ t ∈ I, S.gA γ P (vel γ) t = 0 := fun t ht => by
    rw [IsParallelAlong.gA_const S hγ hP hv ht ht₁]
    show (S.met (γ t₁)).g _ (P t₁) (vel γ t₁) = 0
    rw [hPt, map_neg, _root_.neg_apply, (S.met (γ t₁)).symm (S.met_mem_U (γ t₁))]
    have := (horth t₁ ht₁).2
    simp only [gA] at this
    rw [this, neg_zero]
  have horthJ : ∀ t ∈ I, S.gA γ J (vel γ) t = 0 := fun t ht => by
    show (S.met (γ t)).g _ (J t) (vel γ t) = 0
    rw [(S.met (γ t)).symm (S.met_mem_U (γ t))]
    exact (horth t ht).1
  have horthW : ∀ t ∈ I, S.gA γ W (vel γ) t = 0 := fun t ht => by
    show (S.met (γ t)).g _ (conjBump t₀ t₁ b t • P t) (vel γ t) = 0
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    have := hPv t ht
    simp only [gA] at this
    rw [this, mul_zero]
  have hden : (t₁ - t₀) * (b - t₁) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hW0 : W t₀ = 0 := by simp [hW_def, conjCorrector, conjBump]
  have hWb : W b = 0 := by simp [hW_def, conjCorrector, conjBump]
  have hW1 : W t₁ = P t₁ := by
    simp only [hW_def, conjCorrector, conjBump, div_self hden, one_smul]
  have hsub1 : Icc t₀ t₁ ⊆ I := fun t ht => hIcc ⟨ht.1, ht.2.trans h1b.le⟩
  have hsub2 : Icc t₁ b ⊆ I := fun t ht => hIcc ⟨h01.le.trans ht.1, ht.2⟩
  have hu1 : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le h01.le
  -- `I(J) = 0` on `[t₀, t₁]`
  have hIJ : S.indexForm γ J t₀ t₁ = 0 := by
    have hd : ∀ x ∈ uIcc t₀ t₁, HasDerivAt (S.gA γ (S.covDA γ J) J) (S.indexDensity γ J x) x :=
      fun x hx => by
        have hxI := hsub1 (by rwa [hu1] at hx)
        have := S.hasDerivAt_gA_covDA_jacobi hγ hxI (hJ x hxI) (hJC.alongDiffAt hxI)
        exact this
    show (∫ t in t₀..t₁, S.indexDensity γ J t) = 0
    rw [integral_eq_sub_of_hasDerivAt hd (S.indexDensity_intervalIntegrable hγ hJC h01 hsub1)]
    simp [gA, hJ0, hJ1]
  -- `B(J, W) = −α` on `[t₀, t₁]`
  have hB : S.indexBilin γ J W t₀ t₁ = -α := by
    have hd : ∀ x ∈ uIcc t₀ t₁, HasDerivAt (S.gA γ (S.covDA γ J) W) (S.bilinDensity γ J W x) x :=
      fun x hx => by
        have hxI := hsub1 (by rwa [hu1] at hx)
        exact S.hasDerivAt_gA_covDA_jacobi hγ hxI (hJ x hxI) (hWC.alongDiffAt hxI)
    show (∫ t in t₀..t₁, S.bilinDensity γ J W t) = -α
    rw [integral_eq_sub_of_hasDerivAt hd (S.bilinDensity_intervalIntegrable hγ hJC hWC h01 hsub1)]
    simp only [gA, hW0, hW1, hPt, map_zero, sub_zero, map_neg, hα_def]
  have hqJ := S.indexDensity_intervalIntegrable hγ hJC h01 hsub1
  have hqW := S.indexDensity_intervalIntegrable hγ hWC h01 hsub1
  have hbJW := S.bilinDensity_intervalIntegrable hγ hJC hWC h01 hsub1
  have hquad : ∀ ε : ℝ,
      S.indexForm γ (fun t => J t + ε • W t) t₀ t₁ + S.indexForm γ (fun t => ε • W t) t₁ b =
        -2 * ε * α + ε ^ 2 * (S.indexForm γ W t₀ t₁ + S.indexForm γ W t₁ b) := by
    intro ε
    have e1 : S.indexForm γ (fun t => J t + ε • W t) t₀ t₁ =
        S.indexForm γ J t₀ t₁ + 2 * ε * S.indexBilin γ J W t₀ t₁ +
          ε ^ 2 * S.indexForm γ W t₀ t₁ := by
      show (∫ t in t₀..t₁, S.indexDensity γ (fun t => J t + ε • W t) t) =
        (∫ t in t₀..t₁, S.indexDensity γ J t) + 2 * ε * (∫ t in t₀..t₁, S.bilinDensity γ J W t) +
          ε ^ 2 * (∫ t in t₀..t₁, S.indexDensity γ W t)
      rw [integral_congr (g := fun t => S.indexDensity γ J t + 2 * ε * S.bilinDensity γ J W t +
        ε ^ 2 * S.indexDensity γ W t) fun t ht => by
          have htI := hsub1 (by rwa [hu1] at ht)
          exact S.indexDensity_add_smul (hJC.alongDiffAt htI) (hWC.alongDiffAt htI) ε]
      rw [integral_add (hqJ.add (hbJW.const_mul (2 * ε))) (hqW.const_mul (ε ^ 2)),
        integral_add hqJ (hbJW.const_mul (2 * ε)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have e2 : S.indexForm γ (fun t => ε • W t) t₁ b = ε ^ 2 * S.indexForm γ W t₁ b := by
      show (∫ t in t₁..b, S.indexDensity γ (fun t => ε • W t) t) =
        ε ^ 2 * (∫ t in t₁..b, S.indexDensity γ W t)
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t ht => ?_
      have htI := hsub2 (by rwa [uIcc_of_le h1b.le] at ht)
      exact S.indexDensity_smul (hWC.alongDiffAt htI) ε
    rw [e1, e2, hIJ, hB]
    ring
  set β := S.indexForm γ W t₀ t₁ + S.indexForm γ W t₁ b with hβ_def
  have hεpos : 0 < conjEps α β := div_pos hα (by positivity)
  refine ⟨hα, hεpos, hJC, hPC, hWC, fun t ht => ⟨horthJ t ht, horthW t ht⟩, hW0, hWb, hW1, hIJ, hB,
    fun ε => ⟨hquad ε, fun hε => ?_⟩⟩
  rw [hε]
  have hden' : 0 < |β| + 1 := by positivity
  have hkey : conjEps α β * (|β| + 1) = α := div_mul_cancel₀ α hden'.ne'
  have hb' : β ≤ |β| := le_abs_self β
  have h1 : conjEps α β * |β| < α := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg (conjEps α β))]

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_dddec2f55e321967) := @SingularityLab.Geometry.__p2m_sourceProof_dddec2f55e321967
