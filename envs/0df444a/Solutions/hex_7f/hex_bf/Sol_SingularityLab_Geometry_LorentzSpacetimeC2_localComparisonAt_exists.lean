-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:30:36.692574+00:00
-- url     : https://prove2.me/submissions/55ff0157-b98a-4f9c-bb46-f1b80911e154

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
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_ee.hex_31.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_domainProps_of_tube
import Theorems.hex_23.hex_2a.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_inner
import Theorems.hex_d2.hex_92.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_log
import Theorems.hex_de.hex_9d.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_gaussProps_of_tube
import Theorems.hex_35.hex_ef.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_piece_causal
import Theorems.hex_35.hex_e0.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_piece_timelike_log
import Theorems.hex_83.hex_8a.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pw_compare
import Theorems.hex_03.hex_b5.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pw_compare_timelike
import Theorems.hex_e0.hex_01.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialProps_of_tube
import Theorems.hex_b0.hex_12.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialVelocityProps
import Theorems.hex_74.hex_fc.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_zeroProps_of_tube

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









private theorem coneT.coneC {y u : E} (h : S.coneT e he y u) : S.coneC e he y u :=
  ⟨by rintro rfl; simp [coneT] at h, h.1.le, h.2.le⟩



private theorem coneC_of_c0 {y u : E} (h : S.coneC0 e he y u) (hu : u ≠ 0) : S.coneC e he y u :=
  ⟨hu, h⟩

private theorem coneT_of_c0 {y u : E} (hy : y ∈ e.target) (h : S.coneC0 e he y u)
    (hlt : (S.metric e he).g y u u < 0) : S.coneT e he y u := by
  have hu : u ≠ 0 := by rintro rfl; simp at hlt
  exact ⟨hlt, coneC_time_neg hy (coneC_of_c0 h hu)⟩





private theorem coneC0_zero (y : E) : S.coneC0 e he y 0 := by simp [coneC0]











end LorentzSpacetimeC2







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

/-- The SG-27 block `QDerivProps`. -/
private theorem qDerivProps (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hG : ExpGaussProps S e he x₀ ρ κ) : QDerivProps S e he x₀ r Φ :=
  fun _ hx _ _ hηt hd => hasDerivAt_logQ hD hL hG hx hηt hd





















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



end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}















/-- **Main root (§4–§6)**: one `ρ, κ, r, Φ` for all blocks of the same actual endpoint map. -/
private theorem uniformLocalExp (S : LorentzSpacetimeC2 E X) : SG26Spec.UniformLocalExp S := by
  intro e he p hp
  obtain ⟨ρ, r, Φ, hρ, htar, hT, hlog⟩ := exists_log (S := S) he hp
  exact ⟨ρ, 1 / 2, r, Φ, hρ, by norm_num, domainProps_of_tube he htar hT,
    zeroProps_of_tube he htar hT hρ, hlog, radialProps_of_tube he htar hT,
    gaussProps_of_tube he htar hT⟩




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

private theorem mono (hQQ : ∀ σ a b, Q σ a b → Q' σ a b) (h : PWC2 Q c a b) : PWC2 Q' c a b := by
  induction h with
  | piece σ hσ heq => exact .piece σ (hQQ _ _ _ hσ) heq
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

end PWC2

namespace PWC2





end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}





































private theorem TLPiece.cc {σ : ℝ → X} {a b : ℝ} (h : S.TLPiece σ a b) : S.CCPiece σ a b :=
  ⟨h.1, fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := h.2 t ht
    refine ⟨h1, h2, fun h0 => ?_, h3.le, h4⟩
    simp [gA, h0] at h3⟩

private theorem pw_timelike_causal {c : ℝ → X} {a b : ℝ} (h : S.IsPWFutureTimelikeC2 c a b) :
    S.IsPWFutureCausalC2 c a b :=
  PWC2.mono (fun _ _ _ hσ => TLPiece.cc hσ) h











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

private theorem expLogProps_mono (hL : ExpLogProps S e x₀ ρ r Φ) {r' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) :
    ExpLogProps S e x₀ ρ r' Φ := by
  obtain ⟨-, hrρ, hinj, hval, hcd, hself, huniq, hder⟩ := hL
  have hsub : Metric.ball x₀ r' ⊆ Metric.ball x₀ r := Metric.ball_subset_ball hr
  exact ⟨h0, hr.trans hrρ, hinj, fun x hx y hy => hval x (hsub hx) y (hsub hy),
    hcd.mono (prod_mono hsub hsub), fun x hx => hself x (hsub hx),
    fun x hx v hv hev => huniq x (hsub hx) v hv (hsub hev), fun x hx => hder x (hsub hx)⟩

private theorem exists_T0_ball (hD : ExpDomainProps S e x₀ ρ κ) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, S.coneT e he y (S.timeField e he x₀) := by
  have hx₀ : x₀ ∈ e.target := hD.1 (Metric.mem_ball_self hρ)
  have hU : x₀ ∈ (S.metric e he).U := by rw [S.domain]; exact hx₀
  have hg : ContinuousAt (S.metric e he).g x₀ := ((S.metric e he).contDiffAt_g hU).continuousAt
  have hT : ContinuousAt (S.timeField e he) x₀ :=
    (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds hx₀)
  have hTT := timeField_neg_target (S := S) (he := he) hx₀
  have h1 : ∀ᶠ y in 𝓝 x₀,
      (S.metric e he).g y (S.timeField e he x₀) (S.timeField e he x₀) < 0 :=
    ((hg.clm_apply continuousAt_const).clm_apply continuousAt_const).eventually
      (gt_mem_nhds hTT)
  have h2 : ∀ᶠ y in 𝓝 x₀,
      (S.metric e he).g y (S.timeField e he y) (S.timeField e he x₀) < 0 :=
    ((hg.clm_apply hT).clm_apply continuousAt_const).eventually (gt_mem_nhds hTT)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  exact ⟨δ, hδ, fun y hy => hb hy⟩

















private theorem radial_tlPiece (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hT : S.coneT e he (e x) (logVec e Φ x y)) : S.TLPiece (S.radialC e Φ x y) 0 1 := by
  refine ⟨zero_lt_one, fun s hs => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := radial_piece_aux hD hκ hL hR hG hx hy hT.coneC hs
  refine ⟨h1, h2, ?_, h4⟩
  rw [radial_gA hD hκ hL hR hG hx hy hs]; exact hT.1



private theorem logRel0_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : X} (hx : x ∈ chartBallSet e x₀ r) :
    S.logRel0 e he Φ x x := by
  show S.coneC0 e he (e x) (Φ (e x) (e x))
  rw [log_self hL hx.2]; exact coneC0_zero _

private theorem logRho_self (hL : ExpLogProps S e x₀ ρ r Φ) {x : X} (hx : x ∈ chartBallSet e x₀ r) :
    S.logRho e he Φ x x = 0 := by
  simp only [logRho, logQ, logVec_apply, log_self hL hx.2, map_zero, neg_zero, Real.sqrt_zero]



private theorem __p2m_sourceProof_e2a849e0f4b9ea6e (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) {p : X} (hp : p ∈ e.source) :
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalComparisonAt S e he p ρ κ ro ri Φ := by
  obtain ⟨ρ, κ, r, Φ, hρ, hκ, hD, hZ, hL, hR, hG⟩ := uniformLocalExp S e he p hp
  obtain ⟨δ, hδ, hT0⟩ := exists_T0_ball (he := he) hD hρ
  have hr : 0 < r := hL.1
  set ro := min r δ with hro_def
  have hro : 0 < ro := lt_min hr hδ
  have hLo : ExpLogProps S e (e p) ρ ro Φ := expLogProps_mono hL hro (min_le_left _ _)
  have hT₀ : ∀ y ∈ Metric.ball (e p) ro, S.coneT e he y (S.timeField e he (e p)) :=
    fun y hy => hT0 y (Metric.ball_subset_ball (min_le_right _ _) hy)
  obtain ⟨ri, hri, hriro, hin⟩ := exists_inner hD hZ hLo
  have hUR : chartBallSet e (e p) ri ⊆ chartBallSet e (e p) ro := fun z hz =>
    ⟨hz.1, Metric.ball_subset_ball hriro hz.2⟩
  have hradR : ∀ x ∈ chartBallSet e (e p) ri, ∀ y ∈ chartBallSet e (e p) ri,
      ∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y s ∈ chartBallSet e (e p) ro := by
    intro x hx y hy s hs
    obtain ⟨hsrc, -, -, hread, -⟩ := radial_basic hD hκ hLo hR (hUR hx) (hUR hy) hs
    refine ⟨hsrc, ?_⟩
    show e (S.radialC e Φ x y s) ∈ Metric.ball (e p) ro
    rw [hread]; exact hin _ hx.2 _ hy.2 s hs
  have hdata : LocalCausalDataProps S e he p ρ κ ro ri Φ := by
    refine ⟨hρ, hκ, hri, hriro, hLo.2.1, hD, hZ, hLo, hR, hG,
      e.isOpen_inter_preimage Metric.isOpen_ball, e.isOpen_inter_preimage Metric.isOpen_ball,
      ⟨hp, Metric.mem_ball_self hri⟩, hUR, hT₀, fun x hx y hy => ?_⟩
    obtain ⟨h0, h1⟩ := radial_ends hD hLo (hUR hx) (hUR hy)
    exact ⟨log_mem hLo (hUR hx).2 (hUR hy).2, h0, h1, fun s hs =>
      ⟨(radial_basic hD hκ hLo hR (hUR hx) (hUR hy) hs).2.2.2.2, hradR x hx y hy s hs⟩⟩
  have hsc : SinglePieceCausalProps S e he (e p) ro Φ := by
    intro x hx η a b hab hη h0
    have hηt : ∀ t ∈ Icc a b, e (e.symm (η t)) = η t := fun t ht =>
      e.right_inv (hD.1 (ball_r_sub hLo (hη t ht).1))
    obtain ⟨h1, h2, h3⟩ := piece_causal hD hκ hZ hLo hR hG hT₀ hx.2 hab
      (fun t ht => (hη t ht).2.1) (fun t ht => (hη t ht).1) (fun t ht => (hη t ht).2.2) h0
    refine ⟨h1, h2, ?_⟩
    simp only [logRho, logQ, logVec_apply, hηt b ⟨hab, le_rfl⟩, hηt a ⟨le_rfl, hab⟩]
    exact h3
  have hst : SinglePieceTimelikeProps S e he (e p) ro Φ := by
    intro x hx η a b hab hη h0
    have hηt : ∀ t ∈ Icc a b, e (e.symm (η t)) = η t := fun t ht =>
      e.right_inv (hD.1 (ball_r_sub hLo (hη t ht).1))
    obtain ⟨h1, h3⟩ := piece_timelike_log hD hκ hZ hLo hR hG hx.2 hab
      (fun t ht => (hη t ht).2.1) (fun t ht => (hη t ht).1) (fun t ht => (hη t ht).2.2) h0
    refine ⟨h1, ?_⟩
    simp only [logRho, logQ, logVec_apply, hηt b ⟨hab.le, le_rfl⟩, hηt a ⟨le_rfl, hab.le⟩]
    exact h3
  have hpc : PWCausalCompareProps S e he (e p) ro Φ := by
    intro x hx c a b hc hcR h0
    obtain ⟨h1, h2, h3⟩ := pw_compare hD hκ hZ hLo hR hG hT₀ hx hc hcR h0
    have hab : a ≤ b := (hc.lt (fun _ _ _ hσ => hσ.1)).le
    refine ⟨h1, h2, h3, fun hT => ?_⟩
    have hle : S.logQ e he Φ x (c b) ≤ S.logQ e he Φ x (c a) :=
      h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    exact coneT_of_c0 (hD.1 (ball_r_sub hLo hx.2)) (h1 b ⟨hab, le_rfl⟩)
      (lt_of_le_of_lt hle hT.1)
  have hpt : PWTimelikeCompareProps S e he (e p) ro Φ := by
    intro x hx c a b hc hcR h0
    exact ⟨pw_compare_timelike hD hκ hZ hLo hR hG hx hc hcR h0,
      (pw_compare hD hκ hZ hLo hR hG hT₀ hx (pw_timelike_causal hc) hcR h0).2.2⟩
  have hconn : LocalConnectProps S e he (e p) ro ri Φ := by
    intro x hx y hy
    obtain ⟨hend0, hend1⟩ := radial_ends hD hLo (hUR hx) (hUR hy)
    refine ⟨⟨fun hT => ?_, fun hC => ?_⟩, ⟨fun h0 => ?_, fun hC => ?_⟩⟩
    · exact ⟨S.radialC e Φ x y, 0, 1,
        PWC2.piece _ (radial_tlPiece hD hκ hLo hR hG (hUR hx) (hUR hy) hT) (fun _ _ => rfl),
        hend0, hend1, hradR x hx y hy⟩
    · obtain ⟨c, a, b, hc, hca, hcb, hcR⟩ := hC
      have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
      have h0 : S.logRel0 e he Φ x (c a) := by rw [hca]; exact logRel0_self hLo (hUR hx)
      have := pw_compare_timelike hD hκ hZ hLo hR hG (hUR hx) hc hcR h0 b ⟨hab, le_rfl⟩
      rwa [hcb] at this
    · by_cases hw0 : logVec e Φ x y = 0
      · exact Or.inl (radial_zero_log hD hκ hZ hLo hR (hUR hx) (hUR hy) hw0).1
      · exact Or.inr ⟨S.radialC e Φ x y, 0, 1,
          PWC2.piece _ (radial_ccPiece hD hκ hLo hR hG (hUR hx) (hUR hy) ⟨hw0, h0⟩)
            (fun _ _ => rfl), hend0, hend1, hradR x hx y hy⟩
    · rcases hC with hxy | ⟨c, a, b, hc, hca, hcb, hcR⟩
      · subst hxy; exact logRel0_self hLo (hUR hx)
      · have hab : a ≤ b := (hc.lt (fun _ _ _ hσ => hσ.1)).le
        have h0 : S.logRel0 e he Φ x (c a) := by rw [hca]; exact logRel0_self hLo (hUR hx)
        have := (pw_compare hD hκ hZ hLo hR hG hT₀ (hUR hx) hc hcR h0).1 b ⟨hab, le_rfl⟩
        rwa [hcb] at this
  have hrmax : RadialMaxProps S e he (e p) ro ri Φ := by
    intro x hx y hy h0
    obtain ⟨hend0, hend1⟩ := radial_ends hD hLo (hUR hx) (hUR hy)
    refine ⟨hend0, hend1, hradR x hx y hy,
      radial_properTime hD hκ hLo hR hG (hUR hx) (hUR hy),
      fun hw0 => radial_ccPiece hD hκ hLo hR hG (hUR hx) (hUR hy) ⟨hw0, h0⟩,
      fun hT => radial_tlPiece hD hκ hLo hR hG (hUR hx) (hUR hy) hT, fun hw0 => ?_, ?_⟩
    · obtain ⟨hxy, hconst⟩ := radial_zero_log hD hκ hZ hLo hR (hUR hx) (hUR hy) hw0
      refine ⟨hxy, hconst, ?_⟩
      rw [radial_properTime hD hκ hLo hR hG (hUR hx) (hUR hy)]
      simp only [logRho, logQ, hw0, map_zero, neg_zero, Real.sqrt_zero]
    · intro c a b hc hcR hca hcb
      have h0' : S.logRel0 e he Φ x (c a) := by rw [hca]; exact logRel0_self hLo (hUR hx)
      have := (pw_compare hD hκ hZ hLo hR hG hT₀ (hUR hx) hc hcR h0').2.2
      rw [hca, hcb, logRho_self hLo (hUR hx), sub_zero] at this
      exact this
  exact ⟨ρ, κ, ro, ri, Φ, hdata, radialVelocityProps hD hκ hL hR hG, qDerivProps hD hLo hG,
    hsc, hst, hpc, hpt, hconn, hrmax⟩











end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_e2a849e0f4b9ea6e) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_e2a849e0f4b9ea6e
