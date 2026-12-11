-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:44:01.846879+00:00
-- url     : https://prove2.me/submissions/4095439f-5c1b-4318-9ff8-31005e754852

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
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
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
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
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_9d.hex_be.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_TLPiece_comp_div
import Theorems.hex_5b.hex_7c.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_cornerStrictProps
import Theorems.hex_7f.hex_bf.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_localComparisonAt_exists
import Theorems.hex_54.hex_13.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_properTimeC2_comp_div
import Theorems.hex_82.hex_c8.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_spliceProps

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
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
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

namespace SG27Cone

variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E} (hT : b T T < 0)
include hb hT











end SG27Cone

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}

































end LorentzSpacetimeC2



private theorem contDiffAt_chart_of_pref {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    ContDiffAt ℝ 1 (fun s => e (σ s)) t := by
  set c := chartAt E (σ t)
  have hτ : ContDiffAt ℝ 1 (transition c e) (c (σ t)) :=
    (transition_contDiffAt (chart_mem_atlas E (σ t)) he
      (mem_transition_source (mem_chart_source E (σ t)) ht)).of_le (by norm_num)
  exact (hτ.comp t h).congr_of_eventuallyEq (chart_curve_eventuallyEq hc (mem_chart_source E _))



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}





private theorem log_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : E} (hx : x ∈ Metric.ball x₀ r) :
    Φ x x = 0 :=
  hL.2.2.2.2.2.1 x hx





































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem continuousAt_deriv_of_c1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (h : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  exact ((hf.mono hvu).continuousOn_deriv_of_isOpen hv le_rfl).continuousAt (hv.mem_nhds hxv)

private theorem aeEq_uIoc_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Ioo a b)) : f =ᵐ[volume.restrict (uIoc a b)] g := by
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h)

namespace LorentzSpacetimeC2



variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

private theorem continuousAt_chartSpeedC2 {η : ℝ → E} {t : ℝ} (hη : ContDiffAt ℝ 1 η t)
    (ht : η t ∈ e.target) : ContinuousAt (S.chartSpeedC2 e he η) t := by
  have hU : η t ∈ (S.metric e he).U := by rw [S.domain]; exact ht
  have hg : ContinuousAt (fun s => (S.metric e he).g (η s)) t :=
    ContinuousAt.comp (g := (S.metric e he).g) (f := η)
      ((S.metric e he).contDiffAt_g hU).continuousAt hη.continuousAt
  have hd := continuousAt_deriv_of_c1 hη
  exact ((hg.clm_apply hd).clm_apply hd).neg.sqrt























end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace PWC2

variable {Y : Type*} {Q Q' : (ℝ → Y) → ℝ → ℝ → Prop} {c : ℝ → Y} {a b : ℝ}





end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

















private theorem c1_eventually {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    ∀ᶠ s in 𝓝 t, σ s ∈ e.source ∧ ContinuousAt σ s ∧ ContDiffAt ℝ 1 (fun r => e (σ r)) s := by
  have hce := contDiffAt_chart_of_pref hc h he ht
  have hev := eventually_mem_source hc ht
  have hcd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 (fun s => e (σ s)) s := hce.eventually (by simp)
  filter_upwards [hev.eventually_nhds, hcd] with s hs hcs
  refine ⟨hs.self_of_nhds, ?_, hcs⟩
  have h1 : ContinuousAt (fun s => e.symm (e (σ s))) s :=
    (e.continuousAt_symm (e.map_source hs.self_of_nhds)).comp (f := fun s => e (σ s))
      hcs.continuousAt
  exact h1.congr (hs.mono fun u hu => e.left_inv hu)



private theorem speed_eventuallyEq {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) =ᶠ[𝓝 t]
      S.chartSpeedC2 e he (fun s => e (σ s)) := by
  filter_upwards [c1_eventually hc h he ht] with s hs
  simp only [chartSpeedC2]
  rw [S.gA_vel_chart (curveDiffAt_of_c1 he hs.1 hs.2.1 hs.2.2) he hs.1]

private theorem continuousAt_speed {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t) :
    ContinuousAt (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) t := by
  have he := chart_mem_atlas E (σ t)
  have ht := mem_chart_source E (σ t)
  have := continuousAt_chartSpeedC2 (S := S) (he := he)
    (contDiffAt_chart_of_pref hc h he ht) ((chartAt E (σ t)).map_source ht)
  exact this.congr (speed_eventuallyEq hc h he ht).symm

private theorem CCPiece.continuousOn_speed {σ : ℝ → X} {a b : ℝ} (h : S.CCPiece σ a b) :
    ContinuousOn (fun s => Real.sqrt (-(S.gA σ (vel σ) (vel σ) s))) (Icc a b) :=
  fun t ht => (continuousAt_speed (h.2 t ht).1 (h.2 t ht).2.1).continuousWithinAt

private theorem speed_congr {c σ : ℝ → X} {t : ℝ} (h : c =ᶠ[𝓝 t] σ) :
    Real.sqrt (-(S.gA c (vel c) (vel c) t)) = Real.sqrt (-(S.gA σ (vel σ) (vel σ) t)) := by
  simp only [gA, vel_congr (E := E) h, h.self_of_nhds]

private theorem speed_eqOn {c σ : ℝ → X} {a b : ℝ} (heq : EqOn c σ (Icc a b)) :
    EqOn (fun t => Real.sqrt (-(S.gA c (vel c) (vel c) t)))
      (fun t => Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))) (Ioo a b) := fun _ ht =>
  speed_congr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
    fun _ hu => heq (Ioo_subset_Icc_self hu))

private theorem pw_integrable {c : ℝ → X} {a b : ℝ} (h : S.IsPWFutureCausalC2 c a b) :
    IntervalIntegrable (fun t => Real.sqrt (-(S.gA c (vel c) (vel c) t))) volume a b := by
  unfold IsPWFutureCausalC2 at h
  induction h with
  | @piece a b σ hσ heq =>
    have hσ' : S.CCPiece σ a b := hσ
    have hi : IntervalIntegrable (fun t => Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))) volume a b :=
      (CCPiece.continuousOn_speed hσ').intervalIntegrable_of_Icc hσ'.1.le
    rw [intervalIntegrable_iff] at hi ⊢
    exact hi.congr (aeEq_uIoc_of_eqOn_Ioo hσ'.1.le (speed_eqOn heq).symm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pw_properTime_add {c : ℝ → X} {a b d : ℝ} (h₁ : S.IsPWFutureCausalC2 c a b)
    (h₂ : S.IsPWFutureCausalC2 c b d) :
    S.properTimeC2 c a d = S.properTimeC2 c a b + S.properTimeC2 c b d :=
  (intervalIntegral.integral_add_adjacent_intervals (pw_integrable h₁) (pw_integrable h₂)).symm

private theorem properTime_congr_piece {c σ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (heq : EqOn c σ (Icc a b)) : S.properTimeC2 c a b = S.properTimeC2 σ a b := by
  unfold properTimeC2
  refine intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 ?_)
  exact aeEq_uIoc_of_eqOn_Ioo hab (speed_eqOn heq)

private theorem TLPiece.cc {σ : ℝ → X} {a b : ℝ} (h : S.TLPiece σ a b) : S.CCPiece σ a b :=
  ⟨h.1, fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := h.2 t ht
    refine ⟨h1, h2, fun h0 => ?_, h3.le, h4⟩
    simp [gA, h0] at h3⟩













variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- §4 **the actual corner surgery inside an arbitrary open set `C`**. -/
private theorem __p2m_sourceProof_f214f0dda820a425 (S : LorentzSpacetimeC2 E X) : CornerSurgeryProps S := by
  intro C hC σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin hC₀ hC₁ hnot α β haα hαm hmβ hβb
  -- the chart at the join and the frozen SG-27/SG-28 comparison data
  let e : OpenPartialHomeomorph X E := chartAt E (σ₀ m)
  let z : X := σ₀ m
  obtain ⟨ρ, κ, ro, ri, Φ, hLC⟩ :=
    localComparisonAt_exists S e (chart_mem_atlas E z) (mem_chart_source E z)
  obtain ⟨-, hκ, hri, hriro, -, hD, -, hL, -, -, -, hUopen, hpU, hUR, -, -⟩ := hLC.1
  let U : Set X := chartBallSet e (e z) ri
  let R : Set X := chartBallSet e (e z) ro
  have hUo : IsOpen U := hUopen
  have hRo : IsOpen R := by
    have h := hLC.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, -, -, -, -, -⟩ := hLC.1
    exact hr
  have hUR' : U ⊆ R := hUR
  have hzU : z ∈ U := hpU
  -- joint continuity of the radial family on `U × U × Ioo (-κ) (1+κ)`
  let F : (X × X) × ℝ → X := fun p => S.radialC e Φ p.1.1 p.1.2 p.2
  have hcontF : ContinuousOn F ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) := by
    show ContinuousOn (fun p : (X × X) × ℝ =>
      (fun q : ℝ × (E × E) => S.expCurve e q.2.1 q.2.2 q.1)
        (p.2, (e p.1.1, Φ (e p.1.1) (e p.1.2)))) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ))
    have hpin1 : ContinuousOn (fun p : (X × X) × ℝ => p.1.1) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      (continuous_fst.comp continuous_fst).continuousOn
    have hpin2 : ContinuousOn (fun p : (X × X) × ℝ => p.1.2) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      (continuous_snd.comp continuous_fst).continuousOn
    have hs2 : ContinuousOn (fun p : (X × X) × ℝ => p.2) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      continuous_snd.continuousOn
    have he1 : ContinuousOn (fun p : (X × X) × ℝ => e p.1.1) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      e.continuousOn.comp hpin1 (fun p hp => hp.1.1.1)
    have he2 : ContinuousOn (fun p : (X × X) × ℝ => e p.1.2) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      e.continuousOn.comp hpin2 (fun p hp => hp.1.2.1)
    have hΦcont : ContinuousOn (fun p : (X × X) × ℝ => Φ (e p.1.1) (e p.1.2))
        ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      hL.2.2.2.2.1.continuousOn.comp (he1.prodMk he2)
        (fun p hp => ⟨Metric.ball_subset_ball hriro hp.1.1.2,
          Metric.ball_subset_ball hriro hp.1.2.2⟩)
    have hH : ContinuousOn (fun p : (X × X) × ℝ => (p.2, (e p.1.1, Φ (e p.1.1) (e p.1.2))))
        ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      hs2.prodMk (he1.prodMk hΦcont)
    exact hD.2.2.2.1.comp hH (fun p hp =>
      ⟨hp.2, ⟨ball_r_sub hL (Metric.ball_subset_ball hriro hp.1.1.2),
        log_mem hL (Metric.ball_subset_ball hriro hp.1.1.2)
          (Metric.ball_subset_ball hriro hp.1.2.2)⟩⟩)
  -- the diagonal is constantly the join, and the join is in `C`
  have hzC : z ∈ C := hC₀ m ⟨ham.le, le_rfl⟩
  have hdiag : ∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ z z s = z := by
    have hwz : logVec e Φ z z = 0 := by
      show Φ (e z) (e z) = 0
      exact log_self hL (Metric.ball_subset_ball hriro hpU.2)
    have hrel0zz : S.logRel0 e (chart_mem_atlas E z) Φ z z := by
      show S.coneC0 e (chart_mem_atlas E z) (e z) (Φ (e z) (e z))
      rw [show Φ (e z) (e z) = 0 from hwz]
      refine ⟨?_, ?_⟩ <;> simp [ContinuousLinearMap.map_zero]
    exact ((hLC.2.2.2.2.2.2.2.2 z hzU z hzU hrel0zz).2.2.2.2.2.2.1 hwz).2.1
  -- the tube around the diagonal
  have hKcomp : IsCompact (({z} ×ˢ {z}) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_singleton.prod isCompact_singleton).prod isCompact_Icc
  have hKsub : (({z} ×ˢ {z}) ×ˢ Icc (0 : ℝ) 1) ⊆
      (((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) ∩ F ⁻¹' C) := by
    rintro ⟨⟨p1, p2⟩, s⟩ ⟨hp12, hs1⟩
    obtain ⟨hp1, hp2⟩ := hp12
    subst hp1; subst hp2
    refine ⟨⟨⟨hzU, hzU⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · linarith [hκ, hs1.1]
    · linarith [hκ, hs1.2]
    · show S.radialC e Φ z z s ∈ C
      rw [hdiag s hs1]; exact hzC
  have hDomOpen : IsOpen ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
    (hUo.prod hUo).prod isOpen_Ioo
  have hOpenSet : IsOpen (((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) ∩ F ⁻¹' C) :=
    hcontF.isOpen_inter_preimage hDomOpen hC
  obtain ⟨u, v, huO, hvO, hzu, hIccv, huvsub⟩ :=
    generalized_tube_lemma (isCompact_singleton.prod isCompact_singleton) isCompact_Icc hOpenSet hKsub
  have huNhds : u ∈ 𝓝 ((z, z) : X × X) := huO.mem_nhds (hzu ⟨rfl, rfl⟩)
  rw [nhds_prod_eq] at huNhds
  obtain ⟨u₀, hu₀, u₁, hu₁, hu₀u₁⟩ := Filter.mem_prod_iff.1 huNhds
  have hV₀ : u₀ ∩ U ∈ 𝓝 z := inter_mem hu₀ (hUo.mem_nhds hzU)
  have hV₁ : u₁ ∩ U ∈ 𝓝 z := inter_mem hu₁ (hUo.mem_nhds hzU)
  have hσ₀cont : ContinuousAt σ₀ m := (hσ₀.2 m ⟨ham.le, le_rfl⟩).1
  have hσ₁cont : ContinuousAt σ₁ m := (hσ₁.2 m ⟨le_rfl, hmb.le⟩).1
  have hpre₀ : σ₀ ⁻¹' (u₀ ∩ U) ∈ 𝓝 m := hσ₀cont.preimage_mem_nhds hV₀
  have hV₁' : u₁ ∩ U ∈ 𝓝 (σ₁ m) := by rw [← hjoin]; exact hV₁
  have hpre₁ : σ₁ ⁻¹' (u₁ ∩ U) ∈ 𝓝 m := hσ₁cont.preimage_mem_nhds hV₁' 
  obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.eventually_nhds_iff.mp hpre₀
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hpre₁
  have hδmin : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  -- shortened left end, distinct from the join
  have ha'ex : ∃ a' ∈ Ioo (max α (m - min δ₀ δ₁)) m, σ₀ a' ≠ σ₀ m := by
    by_contra hcon
    push Not at hcon
    have hLm : max α (m - min δ₀ δ₁) < m := max_lt hαm (by linarith)
    have hev : (fun s => chartAt E (σ₀ m) (σ₀ s)) =ᶠ[𝓝[<] m]
        (fun _ => chartAt E (σ₀ m) (σ₀ m)) := by
      filter_upwards [Ioo_mem_nhdsLT hLm] with s hs
      exact congrArg (chartAt E (σ₀ m)) (hcon s hs)
    have hconst : HasDerivWithinAt (fun _ : ℝ => chartAt E (σ₀ m) (σ₀ m)) 0 (Iio m) m :=
      hasDerivWithinAt_const (x := m) (s := Iio m) (c := chartAt E (σ₀ m) (σ₀ m))
    have hg0 : HasDerivWithinAt (fun s => chartAt E (σ₀ m) (σ₀ s)) 0 (Iio m) m :=
      hconst.congr_of_eventuallyEq hev rfl
    have hdw : HasDerivWithinAt (fun s => chartAt E (σ₀ m) (σ₀ s))
        (deriv (fun s => chartAt E (σ₀ m) (σ₀ s)) m) (Iio m) m :=
      ((hσ₀.2 m ⟨ham.le, le_rfl⟩).2.1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
    exact (hσ₀.2 m ⟨ham.le, le_rfl⟩).2.2.1
      ((uniqueDiffWithinAt_Iio m).eq_deriv (Iio m) hdw hg0)
  have hb'ex : ∃ b' ∈ Ioo m (min β (m + min δ₀ δ₁)), σ₁ m ≠ σ₁ b' := by
    by_contra hcon
    push Not at hcon
    have hmM : m < min β (m + min δ₀ δ₁) := lt_min hmβ (by linarith)
    have hev : (fun s => chartAt E (σ₁ m) (σ₁ s)) =ᶠ[𝓝[>] m]
        (fun _ => chartAt E (σ₁ m) (σ₁ m)) := by
      filter_upwards [Ioo_mem_nhdsGT hmM] with s hs
      exact congrArg (chartAt E (σ₁ m)) (hcon s hs).symm
    have hconst : HasDerivWithinAt (fun _ : ℝ => chartAt E (σ₁ m) (σ₁ m)) 0 (Ioi m) m :=
      hasDerivWithinAt_const (x := m) (s := Ioi m) (c := chartAt E (σ₁ m) (σ₁ m))
    have hg0 : HasDerivWithinAt (fun s => chartAt E (σ₁ m) (σ₁ s)) 0 (Ioi m) m :=
      hconst.congr_of_eventuallyEq hev rfl
    have hdw : HasDerivWithinAt (fun s => chartAt E (σ₁ m) (σ₁ s))
        (deriv (fun s => chartAt E (σ₁ m) (σ₁ s)) m) (Ioi m) m :=
      ((hσ₁.2 m ⟨le_rfl, hmb.le⟩).2.1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
    exact (hσ₁.2 m ⟨le_rfl, hmb.le⟩).2.2.1
      ((uniqueDiffWithinAt_Ioi m).eq_deriv (Ioi m) hdw hg0)
  obtain ⟨a', ha'I, ha'ne⟩ := ha'ex
  obtain ⟨b', hb'I, hb'ne⟩ := hb'ex
  have hαa' : α < a' := lt_of_le_of_lt (le_max_left α (m - min δ₀ δ₁)) ha'I.1
  have ha'm : a' < m := ha'I.2
  have hmb' : m < b' := hb'I.1
  have hβb' : b' < β := lt_of_lt_of_le hb'I.2 (min_le_left β (m + min δ₀ δ₁))
  have haa' : a < a' := lt_trans haα hαa'
  have hb'b : b' < b := lt_trans hβb' hβb
  have ha'b' : a' < b' := lt_trans ha'm hmb'
  -- distances from the join
  have hdistL : ∀ t ∈ Icc a' m, dist t m < δ₀ := by
    intro t ht
    have hdt : dist t m = m - t := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2]), neg_sub]
    have h1 : m - t ≤ m - a' := by linarith [ht.1]
    have h2 : m - a' < min δ₀ δ₁ := by
      have := lt_of_le_of_lt (le_max_right α (m - min δ₀ δ₁)) ha'I.1
      linarith
    rw [hdt]; linarith [min_le_left δ₀ δ₁]
  have hdistR : ∀ t ∈ Icc m b', dist t m < δ₁ := by
    intro t ht
    have hdt : dist t m = t - m := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    have h1 : t - m ≤ b' - m := by linarith [ht.2]
    have h2 : b' - m < min δ₀ δ₁ := by
      have := lt_of_lt_of_le hb'I.2 (min_le_right β (m + min δ₀ δ₁))
      linarith
    rw [hdt]; linarith [min_le_right δ₀ δ₁]
  have ha'U₀ : σ₀ a' ∈ u₀ ∩ U := hb₀ (hdistL a' ⟨le_refl a', ha'm.le⟩)
  have hb'U₁ : σ₁ b' ∈ u₁ ∩ U := hb₁ (hdistR b' ⟨hmb'.le, le_refl b'⟩)
  have ha'U : σ₀ a' ∈ U := ha'U₀.2
  have hb'U : σ₁ b' ∈ U := hb'U₁.2
  have ha'R : σ₀ a' ∈ R := hUR' ha'U
  have hb'R : σ₁ b' ∈ R := hUR' hb'U
  have hpair_u : (σ₀ a', σ₁ b') ∈ u := hu₀u₁ ⟨ha'U₀.1, hb'U₁.1⟩
  -- contained in the frozen SG-27 inner/outer balls on the shortened intervals
  have hR0 : ∀ t ∈ Icc a' m, σ₀ t ∈ R := fun t ht => hUR' (hb₀ (hdistL t ht)).2
  have hR1 : ∀ t ∈ Icc m b', σ₁ t ∈ R := fun t ht => hUR' (hb₁ (hdistR t ht)).2
  have hσ₀' : S.CCPiece σ₀ a' m :=
    ⟨ha'm, fun t ht => hσ₀.2 t ⟨le_trans haa'.le ht.1, ht.2⟩⟩
  have hσ₁' : S.CCPiece σ₁ m b' :=
    ⟨hmb', fun t ht => hσ₁.2 t ⟨ht.1, le_trans ht.2 hb'b.le⟩⟩
  -- the frozen SG-28 strict corner at the same join
  have hstrict := cornerStrictProps (S := S) (e := e) (he := chart_mem_atlas E z) (p := z)
    (ρ := ρ) (κ := κ) (ro := ro) (ri := ri) (Φ := Φ)
    hLC.1 hLC.2.2.2.2.2.1 hLC.2.2.2.2.2.2.2.2 σ₀ σ₁ a' m b' ha'm hmb'
    hσ₀' hσ₁' hjoin hR0 hR1 ha'U hb'U ha'ne hb'ne hnot
  -- the actual radial `r` and its `C`-containment
  let r : ℝ → X := S.radialC e Φ (σ₀ a') (σ₁ b')
  have hTLr : S.TLPiece r 0 1 := hstrict.2.2.2.2.1
  have hr_end : r 0 = σ₀ a' ∧ r 1 = σ₁ b' := radial_ends hD hL ha'R hb'R
  have hPTr : S.properTimeC2 r 0 1 = S.logRho e (chart_mem_atlas E z) Φ (σ₀ a') (σ₁ b') :=
    hstrict.2.2.2.2.2.1
  have hsum : S.properTimeC2 σ₀ a' m + S.properTimeC2 σ₁ m b' < S.properTimeC2 r 0 1 := by
    rw [← hstrict.2.1, hPTr]
    exact hstrict.2.2.1
  have hrinC : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ C := by
    intro t ht
    have hmem : ((σ₀ a', σ₁ b'), t) ∈ u ×ˢ v := ⟨hpair_u, hIccv ht⟩
    exact (huvsub hmem).2
  -- the three-piece splice
  let s0 : ℝ → X := threeSplice σ₀ r σ₁ a' b'
  let Rmid : ℝ → X := fun t => r ((t - a') / (b' - a'))
  have hTLR : S.TLPiece Rmid a' b' := by
    have h := TLPiece.comp_div hTLr ha'b'
    simpa [Rmid] using h
  have hRPT : S.properTimeC2 Rmid a' b' = S.properTimeC2 r 0 1 := by
    have h : S.properTimeC2 (fun t => r ((t - a') / (b' - a'))) a' b'
        = S.properTimeC2 r 0 1 :=
      properTimeC2_comp_div (S := S) r ha'b'
    simpa [Rmid] using h
  have hCCmid : S.CCPiece Rmid a' b' := hTLR.cc
  have hCC0 : S.CCPiece σ₀ a a' :=
    ⟨haa', fun t ht => hσ₀.2 t ⟨ht.1, le_trans ht.2 ha'm.le⟩⟩
  have hCC2 : S.CCPiece σ₁ b' b :=
    ⟨hb'b, fun t ht => hσ₁.2 t ⟨le_trans hmb'.le ht.1, ht.2⟩⟩
  have heq0 : EqOn s0 σ₀ (Icc a a') := fun t ht => by
    show (if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t) = σ₀ t
    rw [if_pos ht.2]
  have heq1 : EqOn s0 Rmid (Icc a' b') := fun t ht => by
    show (if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t)
      = r ((t - a') / (b' - a'))
    by_cases h₁ : t ≤ a'
    · rw [if_pos h₁]
      have ht_eq : t = a' := le_antisymm h₁ ht.1
      subst ht_eq
      simp only [sub_self, zero_div]
      exact hr_end.1.symm
    · rw [if_neg h₁]
      by_cases h₂ : t ≤ b'
      · rw [if_pos h₂]
      · exfalso; linarith [ht.2, h₂]
  have heq2 : EqOn s0 σ₁ (Icc b' b) := fun t ht => by
    show (if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t) = σ₁ t
    have h₁ : ¬ t ≤ a' := not_le.2 (lt_of_lt_of_le ha'm (le_trans hmb'.le ht.1))
    rw [if_neg h₁]
    by_cases h₂ : t ≤ b'
    · rw [if_pos h₂]
      have ht_eq : t = b' := le_antisymm h₂ ht.1
      subst ht_eq
      simp only [div_self (ne_of_gt (sub_pos.mpr ha'b'))]
      exact hr_end.2
    · rw [if_neg h₂]
  have hPW0 : S.IsPWFutureCausalC2 s0 a b' :=
    PWC2.trans (PWC2.piece σ₀ hCC0 heq0) (PWC2.piece Rmid hCCmid heq1)
  have hPW : S.IsPWFutureCausalC2 s0 a b :=
    PWC2.trans hPW0 (PWC2.piece σ₁ hCC2 heq2)
  have hCim : ∀ t ∈ Icc a b, s0 t ∈ C := by
    intro t ht
    show (if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t) ∈ C
    by_cases h₁ : t ≤ a'
    · rw [if_pos h₁]
      exact hC₀ t ⟨ht.1, le_trans h₁ ha'm.le⟩
    · rw [if_neg h₁]
      by_cases h₂ : t ≤ b'
      · rw [if_pos h₂]
        exact hrinC ((t - a') / (b' - a'))
          ⟨(div_pos (sub_pos.mpr (not_le.1 h₁)) (sub_pos.mpr ha'b')).le,
           (div_le_one (sub_pos.mpr ha'b')).2 (sub_le_sub_right h₂ a')⟩
      · rw [if_neg h₂]
        exact hC₁ t ⟨le_trans hmb'.le (not_le.1 h₂).le, ht.2⟩
  have hs0a : s0 a = σ₀ a := by
    show (if a ≤ a' then σ₀ a else if a ≤ b' then r ((a - a') / (b' - a')) else σ₁ a) = σ₀ a
    rw [if_pos haa'.le]
  have hs0b : s0 b = σ₁ b := by
    show (if b ≤ a' then σ₀ b else if b ≤ b' then r ((b - a') / (b' - a')) else σ₁ b) = σ₁ b
    have h₁ : ¬ b ≤ a' := not_le.2 (lt_of_lt_of_le ha'm (le_trans hmb'.le hb'b.le))
    rw [if_neg h₁, if_neg (not_le.2 hb'b)]
  -- lengths
  have hPWaa : S.IsPWFutureCausalC2 s0 a a' := PWC2.piece σ₀ hCC0 heq0
  have hPWa'b' : S.IsPWFutureCausalC2 s0 a' b' := PWC2.piece Rmid hCCmid heq1
  have hPWb'b : S.IsPWFutureCausalC2 s0 b' b := PWC2.piece σ₁ hCC2 heq2
  have hPT01 : S.properTimeC2 s0 a b' = S.properTimeC2 s0 a a' + S.properTimeC2 s0 a' b' :=
    pw_properTime_add hPWaa hPWa'b'
  have hPT : S.properTimeC2 s0 a b
      = S.properTimeC2 s0 a a' + S.properTimeC2 s0 a' b' + S.properTimeC2 s0 b' b := by
    rw [pw_properTime_add hPW0 hPWb'b, hPT01]
  have hPTsub : S.properTimeC2 s0 a b
      = S.properTimeC2 σ₀ a a' + S.properTimeC2 r 0 1 + S.properTimeC2 σ₁ b' b := by
    rw [hPT, properTime_congr_piece haa'.le heq0, properTime_congr_piece ha'b'.le heq1,
      properTime_congr_piece hb'b.le heq2]
    rw [hRPT]
  -- the strict improvement of the original splice
  have hSpl : S.properTimeC2 (splice σ₀ σ₁ m) a b
      = S.properTimeC2 σ₀ a m + S.properTimeC2 σ₁ m b :=
    spliceProps S σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin |>.2.2.2.2.2
  have hSplit0 : S.properTimeC2 σ₀ a m = S.properTimeC2 σ₀ a a' + S.properTimeC2 σ₀ a' m :=
    pw_properTime_add (c := σ₀) (PWC2.piece σ₀ hCC0 (fun _ _ => rfl))
      (PWC2.piece σ₀ hσ₀' (fun _ _ => rfl))
  have hSplit1 : S.properTimeC2 σ₁ m b = S.properTimeC2 σ₁ m b' + S.properTimeC2 σ₁ b' b :=
    pw_properTime_add (c := σ₁) (PWC2.piece σ₁ hσ₁' (fun _ _ => rfl))
      (PWC2.piece σ₁ hCC2 (fun _ _ => rfl))
  have hstrict_total : S.properTimeC2 (splice σ₀ σ₁ m) a b < S.properTimeC2 s0 a b := by
    rw [hSpl, hSplit0, hSplit1, hPTsub]
    linarith [hsum]
  exact ⟨a', b', r, hαa', ha'm, hmb', hβb', hTLr, hr_end.1, hr_end.2, hrinC, hsum,
    hPW, hCim, hs0a, hs0b, heq0, heq2, hPTsub, hstrict_total⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_f214f0dda820a425) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_f214f0dda820a425
