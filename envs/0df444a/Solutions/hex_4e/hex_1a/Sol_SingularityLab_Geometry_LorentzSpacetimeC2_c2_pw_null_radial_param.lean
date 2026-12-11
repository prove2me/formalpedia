-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.c2_pw_null_radial_param
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:16:57.510318+00:00
-- url     : https://prove2.me/submissions/6a03e3d6-5812-4e2a-a52b-8b6ccbe1a2d4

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
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec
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
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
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
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.hex_a6.hex_03.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.hex_66.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_8c.hex_49.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_logQ_eq_zero_of_c2_nonchron
import Theorems.hex_85.hex_11.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_piece_chart_cone
import Theorems.hex_b0.hex_12.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialVelocityProps
import Theorems.hex_be.hex_47.Thm_SingularityLab_Geometry_SG27Cone_parallel_of_inner_zero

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
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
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













private theorem coneC_of_c0 {y u : E} (h : S.coneC0 e he y u) (hu : u ≠ 0) : S.coneC e he y u :=
  ⟨hu, h⟩







private theorem coneC0_zero (y : E) : S.coneC0 e he y 0 := by simp [coneC0]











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







private theorem contDiffAt_log (hL : ExpLogProps S e x₀ ρ r Φ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (x, y) :=
  hL.2.2.2.2.1.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hx, hy⟩)

/-- `η′ = D_v expRead(x, w) w′` for `w(t) = Φ(x, η t)`. -/
private theorem hasDerivAt_log (hL : ExpLogProps S e x₀ ρ r Φ) {x : E} (hx : x ∈ Metric.ball x₀ r)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ r) (hd : DifferentiableAt ℝ η t) :
    ∃ w' : E, HasDerivAt (fun s => Φ x (η s)) w' t ∧
      deriv η t = fderiv ℝ (S.expRead e x) (Φ x (η t)) w' := by
  have hΦ := (contDiffAt_log hL hx hηt).differentiableAt (by norm_num)
  have hw := hΦ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk hd.hasDerivAt)
  refine ⟨_, hw, ?_⟩
  have hc := (hasFDerivAt_expRead hL (ball_r_sub hL hx) (log_mem hL hx hηt)).comp_hasDerivAt t hw
  have hev : (fun s => S.expRead e x (Φ x (η s))) =ᶠ[𝓝 t] η := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hηt)] with s hs
    exact log_exp hL hx hs
  exact (hc.congr_of_eventuallyEq hev.symm).deriv



/-- **`Q′ = 2 g(η′, P)`** (same `C¹` log and Gauss). -/
private theorem hasDerivAt_logQ (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x : E} (hx : x ∈ Metric.ball x₀ r)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ r) (hd : DifferentiableAt ℝ η t) :
    HasDerivAt (fun s => (S.metric e he).g x (Φ x (η s)) (Φ x (η s)))
      (2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) t := by
  obtain ⟨w', hw, hdη⟩ := hasDerivAt_log hL hx hηt hd
  have hQ := ((hasDerivAt_const t ((S.metric e he).g x)).clm_apply hw).clm_apply hw
  simp only [zero_apply, zero_add] at hQ
  have hxt : x ∈ e.target := hD.1 (ball_r_sub hL hx)
  have hg := gauss_of hG (ball_r_sub hL hx) (log_mem hL hx hηt) w'
  rw [log_exp hL hx hηt, ← hdη] at hg
  rw [hg]
  exact hQ.congr_deriv (by rw [(isLorentzian_target (S := S) (he := he) hxt).symm w' (Φ x (η t))]; ring)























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





namespace LorentzSpacetimeC2



variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}





private theorem fderiv_expRead_zero (hZ : ExpZeroProps S e x₀ ρ) {x : E} (hx : x ∈ Metric.ball x₀ ρ) :
    fderiv ℝ (S.expRead e x) 0 = ContinuousLinearMap.id ℝ E := (hZ.1 x hx).2.2.2.1.fderiv

/-- The radial velocity `P` at the log of a point of the ball. -/
private theorem log_radial (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) (hc : S.coneC e he x (Φ x y)) :
    S.coneC e he y (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y)) ∧
      (S.metric e he).g y (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y))
        (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y)) = (S.metric e he).g x (Φ x y) (Φ x y) := by
  have hV := radialVelocityProps hD hκ hL hR hG x (ball_r_sub hL hx) (Φ x y) (log_mem hL hx hy)
  have h1 := hV.2.2.2.2.1 hc
  have h2 := hV.2.2.1
  rw [log_exp hL hx hy] at h1 h2
  exact ⟨h1, h2⟩

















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

private theorem lt (hQ : ∀ σ a b, Q σ a b → a < b) (h : PWC2 Q c a b) : a < b := by
  induction h with
  | piece σ hσ _ => exact hQ _ _ _ hσ
  | trans _ _ h₁ h₂ => exact h₁.trans h₂



end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Generic continuity of a finite `PWC2` concatenation, assuming each piece is continuous. -/
private theorem pwc2_continuousOn {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ}
    (hQ : ∀ σ s t, Q σ s t → s < t)
    (hC : ∀ σ s t, Q σ s t → ContinuousOn σ (Icc s t))
    (h : PWC2 Q c a b) : ContinuousOn c (Icc a b) := by
  induction h with
  | piece σ hσ heq => exact (hC _ _ _ hσ).congr heq
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab : a ≤ b := h₁.lt hQ |>.le
    have hbd : b ≤ d := h₂.lt hQ |>.le
    rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact ih₁.union_of_isClosed ih₂ isClosed_Icc isClosed_Icc



/-- Continuity of one actual C² causal piece. -/
private theorem CCPiece.continuousOn {σ : ℝ → X} {a b : ℝ} (h : S.CCPiece σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.2 t ht).1.continuousWithinAt



/-- A finite piecewise actual C² causal curve is continuous on its full closed parameter segment. -/
private theorem IsPWFutureCausalC2.continuousOn {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) : ContinuousOn c (Icc a b) := by
  unfold IsPWFutureCausalC2 at h
  exact pwc2_continuousOn (fun _ _ _ hσ => hσ.1)
    (fun _ _ _ hσ => CCPiece.continuousOn hσ) h









































variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}

private theorem logVec_apply (x y : X) : logVec e Φ x y = Φ (e x) (e y) := rfl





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

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

























private theorem logRel0_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : X} (hx : x ∈ chartBallSet e x₀ r) :
    S.logRel0 e he Φ x x := by
  show S.coneC0 e he (e x) (Φ (e x) (e x))
  rw [log_self hL hx.2]; exact coneC0_zero _

















end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem normalized_log_hasDerivAt_zero (L : E →L[ℝ] ℝ)
    {w : ℝ → E} {k t : ℝ} (hw : HasDerivAt w (k • w t) t) (hL : L (w t) ≠ 0) :
    HasDerivAt (fun s => (L (w s))⁻¹ • w s) 0 t := by
  have hd := ((L.hasFDerivAt.comp_hasDerivAt t hw).inv hL).smul hw
  refine hd.congr_deriv ?_
  rw [smul_smul, ← add_smul]
  have hz : (L (w t))⁻¹ * k + -L (k • w t) / L (w t) ^ 2 = 0 := by
    simp only [map_smul, smul_eq_mul]
    field_simp [hL]
    <;> ring
  change ((L (w t))⁻¹ * k + -L (k • w t) / L (w t) ^ 2) • w t = 0
  rw [hz, zero_smul]

/-- Finite concatenation preserves strict scalar growth and a direction constant
wherever the scalar is positive. Equality at the actual junction is used internally. -/
private theorem pw_strict_direction {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop}
    (hQlt : ∀ σ a b, Q σ a b → a < b) (F : Y → ℝ) (N : Y → E) (P : Y → Prop)
    (hpiece : ∀ σ a b, Q σ a b → (∀ t ∈ Icc a b, P (σ t)) →
      StrictMonoOn (fun t => F (σ t)) (Icc a b) ∧
        ∀ t ∈ Icc a b, 0 < F (σ t) → N (σ t) = N (σ b))
    {c : ℝ → Y} {a b : ℝ} (hc : PWC2 Q c a b)
    (hP : ∀ t ∈ Icc a b, P (c t)) :
    StrictMonoOn (fun t => F (c t)) (Icc a b) ∧
      ∀ t ∈ Icc a b, 0 < F (c t) → N (c t) = N (c b) := by
  revert hP
  induction hc with
  | @piece a b σ hσ heq =>
    intro hP
    obtain ⟨hm, hn⟩ := hpiece σ a b hσ (fun t ht => by rw [← heq ht]; exact hP t ht)
    have hb : b ∈ Icc a b := ⟨(hQlt _ _ _ hσ).le, le_rfl⟩
    constructor
    · intro s hs t ht hst
      simpa only [heq hs, heq ht] using hm hs ht hst
    · intro t ht hp
      rw [heq ht, heq hb]
      exact hn t ht (by simpa only [heq ht] using hp)
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    intro hP
    have hab := h₁.lt hQlt
    have hbd := h₂.lt hQlt
    obtain ⟨hm₁, hn₁⟩ := ih₁ (fun t ht => hP t ⟨ht.1, ht.2.trans hbd.le⟩)
    obtain ⟨hm₂, hn₂⟩ := ih₂ (fun t ht => hP t ⟨hab.le.trans ht.1, ht.2⟩)
    constructor
    · simpa only [Icc_union_Icc_eq_Icc hab.le hbd.le] using
        hm₁.union hm₂ (isGreatest_Icc hab.le) (isLeast_Icc hbd.le)
    · intro t ht hp
      rcases le_or_gt t b with htb | hbt
      · have ht' : t ∈ Icc a b := ⟨ht.1, htb⟩
        have hbpos : 0 < F (c b) := hp.trans_le (hm₁.monotoneOn ht' ⟨hab.le, le_rfl⟩ htb)
        exact (hn₁ t ht' hp).trans (hn₂ b ⟨le_rfl, hbd.le⟩ hbpos)
      · exact hn₂ t ⟨hbt.le, ht.2⟩ hp

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- The derivative calculation uses a common base, which need not be this
piece's initial point. Nonzero log is derived by the local extremum argument. -/
private theorem fixed_base_log_deriv
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ) {x : X}
    (hx : x ∈ chartBallSet e (e p) ro)
    {c : ℝ → X} {a b : ℝ} (hc : S.CCPiece c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (hcone : ∀ t ∈ Icc a b, S.logRel0 e he Φ x (c t))
    (hzero : ∀ t ∈ Icc a b, S.logQ e he Φ x (c t) = 0)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    logVec e Φ x (c t) ≠ 0 ∧ ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun s => logVec e Φ x (c s)) (k • logVec e Φ x (c t)) t := by
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hyt := hcR t htI
  let η : ℝ → E := fun s => e (c s)
  let w : E := Φ (e x) (η t)
  let P : E := fderiv ℝ (S.expRead e (e x)) w w
  have hct := hc.2 t htI
  have hd : DifferentiableAt ℝ η t :=
    (contDiffAt_chart_of_pref hct.1 hct.2.1 he hyt.1).differentiableAt (by norm_num)
  have hdict := piece_chart_cone he hyt.1 hct.1 hct.2.1 hct.2.2.1
    hct.2.2.2.1 hct.2.2.2.2
  have hrel : S.coneC0 e he (e x) w := hcone t htI
  have hw0 : w ≠ 0 := by
    intro hw
    have hread := log_exp hL hx.2 hyt.2
    change S.expRead e (e x) w = η t at hread
    rw [hw, expRead_zero hZ (ball_r_sub hL hx.2)] at hread
    obtain ⟨v, hlogder, hchain⟩ := hasDerivAt_log hL hx.2 hyt.2 hd
    have hDzero := fderiv_expRead_zero hZ (ball_r_sub hL hx.2)
    have hv : v = deriv η t := by
      change deriv η t = fderiv ℝ (S.expRead e (e x)) w v at hchain
      rw [hw, hDzero] at hchain
      exact hchain.symm
    let L : E →L[ℝ] ℝ := (S.metric e he).g (e x) (S.timeField e he (e x))
    have hlin : HasDerivAt (fun s => L (Φ (e x) (η s))) (L v) t :=
      L.hasFDerivAt.comp_hasDerivAt t hlogder
    have hmax : IsLocalMax (fun s => L (Φ (e x) (η s))) t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change L (Φ (e x) (η s)) ≤ L w
      rw [hw, map_zero]
      exact (hcone s (Ioo_subset_Icc_self hs)).2
    have hz := hmax.hasDerivAt_eq_zero hlin
    have hneg : L v < 0 := by
      change (S.metric e he).g (e x) (S.timeField e he (e x)) v < 0
      rw [hread, hv]
      exact hdict.2.1
    linarith
  obtain ⟨hP, hPnorm⟩ := log_radial hD hκ hL hR hG hx.2 hyt.2
    (coneC_of_c0 hrel hw0)
  have hqd := hasDerivAt_logQ hD hL hG hx.2 hyt.2 hd
  have heq : (fun s => (S.metric e he).g (e x)
      (Φ (e x) (η s)) (Φ (e x) (η s))) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hzero s (Ioo_subset_Icc_self hs)
  have hder0 := hqd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq)
  have horth : (S.metric e he).g (η t) P (deriv η t) = 0 := by
    rw [(isLorentzian_target (e.map_source hyt.1)).symm]
    change 2 * (S.metric e he).g (η t) (deriv η t) P = 0 at hder0
    linarith
  obtain ⟨hPnull, hvnull, k, hk, hparallel⟩ := SG27Cone.parallel_of_inner_zero
    (isLorentzian_target (e.map_source hyt.1))
    (timeField_neg_target (e.map_source hyt.1)) hP.2.1 hP.1
    (coneC_time_neg (e.map_source hyt.1) hP) hdict.1.2.1 hdict.1.1 hdict.2.1 horth
  obtain ⟨w', hlogder, hchain⟩ := hasDerivAt_log hL hx.2 hyt.2 hd
  have hw' : w' = k • w := by
    apply fderiv_expRead_injective hL (ball_r_sub hL hx.2) (log_mem hL hx.2 hyt.2)
    rw [← hchain, map_smul]
    exact hparallel
  refine ⟨hw0, k, hk, ?_⟩
  simpa only [logVec_apply, hw'] using hlogder

/-- On one original piece, log time increases strictly and normalized log
is constant on the positive-time part of the closed interval. -/
private theorem fixed_base_piece_control
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ) {x : X}
    (hx : x ∈ chartBallSet e (e p) ro)
    {c : ℝ → X} {a b : ℝ} (hc : S.CCPiece c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (hcone : ∀ t ∈ Icc a b, S.logRel0 e he Φ x (c t))
    (hzero : ∀ t ∈ Icc a b, S.logQ e he Φ x (c t) = 0) :
    let L : E →L[ℝ] ℝ := -((S.metric e he).g (e x) (S.timeField e he (e x)))
    let f : ℝ → ℝ := fun t => L (logVec e Φ x (c t))
    StrictMonoOn f (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < f t →
      (f t)⁻¹ • logVec e Φ x (c t) = (f b)⁻¹ • logVec e Φ x (c b) := by
  have hrig := fun t (ht : t ∈ Ioo a b) => fixed_base_log_deriv hcmp hx hc hcR hcone hzero ht
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  let w : ℝ → E := fun t => logVec e Φ x (c t)
  let L : E →L[ℝ] ℝ := -((S.metric e he).g (e x) (S.timeField e he (e x)))
  let f : ℝ → ℝ := fun t => L (w t)
  let n : ℝ → E := fun t => (f t)⁻¹ • w t
  change StrictMonoOn f (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < f t → n t = n b
  have hwcont : ContinuousOn w (Icc a b) := by
    intro t ht
    have hct := hc.2 t ht
    have hd : DifferentiableAt ℝ (fun s => e (c s)) t :=
      (contDiffAt_chart_of_pref hct.1 hct.2.1 he (hcR t ht).1).differentiableAt (by norm_num)
    obtain ⟨v, hdv, -⟩ := hasDerivAt_log hL hx.2 (hcR t ht).2 hd
    exact hdv.continuousAt.continuousWithinAt
  have hfcont : ContinuousOn f (Icc a b) := L.continuous.comp_continuousOn hwcont
  have hfpos : ∀ t ∈ Ioo a b, 0 < f t := by
    intro t ht
    exact neg_pos.mpr (coneC_time_neg (hD.1 (ball_r_sub hL hx.2))
      (coneC_of_c0 (hcone t (Ioo_subset_Icc_self ht)) (hrig t ht).1))
  have hfstrict : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hfcont
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨k, hk, hwd⟩ := (hrig t ht).2
    have hd : HasDerivAt f (L (k • w t)) t := L.hasFDerivAt.comp_hasDerivAt t hwd
    rw [hd.deriv, map_smul]
    exact mul_pos hk (hfpos t ht)
  have hfb : 0 < f b := by
    have hfa : 0 ≤ f a := neg_nonneg.mpr (hcone a ⟨le_rfl, hc.1.le⟩).2
    exact hfa.trans_lt (hfstrict ⟨le_rfl, hc.1.le⟩ ⟨hc.1.le, le_rfl⟩ hc.1)
  let K : Set ℝ := Icc a b ∩ {t | 0 < f t}
  have hsub : Ioo a b ⊆ K := fun t ht => ⟨Ioo_subset_Icc_self ht, hfpos t ht⟩
  have hncont : ContinuousOn n K :=
    ((hfcont.mono inter_subset_left).inv₀ (fun t ht => ht.2.ne')).smul
      (hwcont.mono inter_subset_left)
  have hnder : ∀ t ∈ Ioo a b, HasDerivAt n 0 t := by
    intro t ht
    obtain ⟨k, hk, hwd⟩ := (hrig t ht).2
    exact normalized_log_hasDerivAt_zero L hwd (hfpos t ht).ne'
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := by dsimp only [m]; constructor <;> linarith [hc.1]
  have hnconst : EqOn n (fun _ => n m) (Ioo a b) := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hnder s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hnder s hs).deriv) ht hm
  have hnconst' : EqOn n (fun _ => n m) K :=
    hnconst.of_subset_closure hncont continuousOn_const hsub
      (by rw [closure_Ioo hc.1.ne]; exact inter_subset_left)
  exact ⟨hfstrict, fun t ht hp => (hnconst' ⟨ht, hp⟩).trans
    (hnconst' ⟨⟨hc.1.le, le_rfl⟩, hfb⟩).symm⟩

/-- An original finite piecewise C¹ causal curve with nonchronological
endpoints follows one actual future null radial geodesic on its whole closed
interval. Junction compatibility is derived, without a geodesic premise on
any input piece or a differentiability premise at its junctions. -/
private theorem __p2m_sourceProof_87eb87ffcdee3381
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ StrictMonoOn θ (Icc a b) ∧
      θ a = 0 ∧ θ b = 1 ∧
      (∀ t ∈ Icc a b, θ t ∈ Icc (0 : ℝ) 1 ∧ c t = S.radialC e Φ (c a) (c b) (θ t)) ∧
      S.IsSpacetimeGeodesic (S.radialC e Φ (c a) (c b)) (Ioo (-κ) (1 + κ)) ∧
      S.CCPiece (S.radialC e Φ (c a) (c b)) 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, S.gA (S.radialC e Φ (c a) (c b))
        (vel (S.radialC e Φ (c a) (c b))) (vel (S.radialC e Φ (c a) (c b))) s = 0) := by
  have hzero := logQ_eq_zero_of_c2_nonchron hcmp hc hcR haU hbU hnot
  have hcmp0 := hcmp
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hx := hUR haU
  let w : ℝ → E := fun t => logVec e Φ (c a) (c t)
  let L : E →L[ℝ] ℝ := -((S.metric e he).g (e (c a)) (S.timeField e he (e (c a))))
  let f : ℝ → ℝ := fun t => L (w t)
  let n : ℝ → E := fun t => (f t)⁻¹ • w t
  have hwcont : ContinuousOn w (Icc a b) := by
    intro t ht
    have hchart : ContinuousWithinAt (fun s => e (c s)) (Icc a b) t :=
      (e.continuousAt (hcR t ht).1).comp_continuousWithinAt (hc.continuousOn t ht)
    have hprod : ContinuousWithinAt (fun s : ℝ => (e (c a), e (c s))) (Icc a b) t :=
      continuousWithinAt_const.prodMk hchart
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun s : ℝ => (e (c a), e (c s))) (x := t)
      (contDiffAt_log hL hx.2 (hcR t ht).2).continuousAt hprod
  have hfcont : ContinuousOn f (Icc a b) := L.continuous.comp_continuousOn hwcont
  obtain ⟨hrelall, -, -, -⟩ := hpwc (c a) hx c a b hc hcR (logRel0_self hL hx)
  let F : X → ℝ := fun y => L (logVec e Φ (c a) y)
  let N : X → E := fun y => (F y)⁻¹ • logVec e Φ (c a) y
  let P : X → Prop := fun y => y ∈ chartBallSet e (e p) ro ∧
    S.logRel0 e he Φ (c a) y ∧ S.logQ e he Φ (c a) y = 0
  have hpiece : ∀ σ u v, S.CCPiece σ u v → (∀ t ∈ Icc u v, P (σ t)) →
      StrictMonoOn (fun t => F (σ t)) (Icc u v) ∧
        ∀ t ∈ Icc u v, 0 < F (σ t) → N (σ t) = N (σ v) := by
    intro σ u v hσ hP
    exact fixed_base_piece_control hcmp0 hx hσ
      (fun t ht => (hP t ht).1) (fun t ht => (hP t ht).2.1)
      (fun t ht => (hP t ht).2.2)
  obtain ⟨hfstrict, hnconst⟩ := pw_strict_direction (Q := S.CCPiece) (fun _ _ _ hσ => hσ.1) F N P
    hpiece hc (fun t ht => ⟨hcR t ht, hrelall t ht, hzero t ht⟩)
  change StrictMonoOn f (Icc a b) at hfstrict
  change ∀ t ∈ Icc a b, 0 < f t → n t = n b at hnconst
  have hwa : w a = 0 := log_self hL hx.2
  have hfa : f a = 0 := by change L (w a) = 0; rw [hwa, map_zero]
  have hfb : 0 < f b := by
    simpa only [hfa] using hfstrict ha hb hab
  have hfpos' : ∀ t ∈ Ioc a b, 0 < f t := by
    intro t ht
    simpa only [hfa] using hfstrict ha ⟨ht.1.le, ht.2⟩ ht.1
  have hwrel : ∀ t ∈ Icc a b, w t = (f t / f b) • w b := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t; rw [hfa, zero_div, zero_smul]; exact hwa
    · have hn := hnconst t ht (hfpos' t ⟨h, ht.2⟩)
      change (f t)⁻¹ • w t = (f b)⁻¹ • w b at hn
      have hv := congrArg (fun v : E => f t • v) hn
      simpa only [smul_smul, mul_inv_cancel₀ (hfpos' t ⟨h, ht.2⟩).ne', one_smul,
        div_eq_mul_inv] using hv
  let θ : ℝ → ℝ := fun t => f t / f b
  have hθcont : ContinuousOn θ (Icc a b) := hfcont.div_const _
  have hθstrict : StrictMonoOn θ (Icc a b) := by
    intro s hs t ht hst
    exact (div_lt_div_iff_of_pos_right hfb).2 (hfstrict hs ht hst)
  have hθa : θ a = 0 := by simp only [θ, hfa, zero_div]
  have hθb : θ b = 1 := by simp only [θ, div_self hfb.ne']
  have hθrange : ∀ t ∈ Icc a b, θ t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rw [← hθa, ← hθb]
    exact ⟨hθstrict.monotoneOn ha ht ht.1, hθstrict.monotoneOn ht hb ht.2⟩
  have hgraph : ∀ t ∈ Icc a b, c t = S.radialC e Φ (c a) (c b) (θ t) := by
    intro t ht
    have hrad := radial_basic hD hκ hL hR hx (hUR hbU) (hθrange t ht)
    apply e.injOn (hcR t ht).1 hrad.1
    rw [hrad.2.2.2.1]
    change e (c t) = S.expRead e (e (c a)) ((f t / f b) • w b)
    rw [← hwrel t ht]
    exact (log_exp hL hx.2 (hcR t ht).2).symm
  have hwb : w b ≠ 0 := by
    intro hw
    have hz : f b = 0 := by change L (w b) = 0; rw [hw, map_zero]
    linarith
  refine ⟨θ, hθcont, hθstrict, hθa, hθb, fun t ht => ⟨hθrange t ht, hgraph t ht⟩,
    ?_, radial_ccPiece hD hκ hL hR hG hx (hUR hbU) ⟨hwb, hrelall b hb⟩, ?_⟩
  · exact (hD.2.1 (e (c a)) (ball_r_sub hL hx.2) (w b) (log_mem hL hx.2 (hUR hbU).2)).2.1
  · intro s hs
    rw [radial_gA hD hκ hL hR hG hx (hUR hbU) hs]
    exact hzero b hb



end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_87eb87ffcdee3381) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_87eb87ffcdee3381
