-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:43:55.797476+00:00
-- url     : https://prove2.me/submissions/2c9cff39-5bab-462a-a240-055bf7ed620d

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
import Theorems.hex_40.hex_d0.Thm_SingularityLab_Geometry_FormAlg_exists_orthonormal_of_posDef
import Theorems.hex_fa.hex_dd.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_gA_vel_const
import Theorems.hex_97.hex_9b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_parallel_vel
import Theorems.hex_f9.hex_c1.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_conjugateScaleProps
import Theorems.hex_72.hex_e5.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_parallelAlong
import Theorems.hex_55.hex_e1.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isGenericAtC2_iff_tidalA_timelike
import Theorems.hex_52.hex_06.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_tidalA_eq_zero_timelike_avg
import Theorems.hex_23.hex_36.Thm_SingularityLab_MatrixODE_PlateauAverageNonneg_comp_affine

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] (M : LorentzMetricC2 E)









@[simp] private theorem riemOp_apply (x v w u : E) : M.riemOp x v w u = M.riem x u v w := rfl









end LorentzMetricC2



end SingularityLab.Geometry

end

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




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}















/-- **Invariance of the averaged condition under affine reparametrisation** (`a ≠ 0`; `a > 0` is
an orientation-preserving rescaling plus translation, `a < 0` includes reversal). -/
private theorem plateauAverageNonneg_comp_affine_iff (r : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    PlateauAverageNonneg (fun s => a ^ 2 * r (a * s + b)) ↔ PlateauAverageNonneg r := by
  refine ⟨fun h => ?_, fun h => h.comp_affine ha b⟩
  have h2 := h.comp_affine (inv_ne_zero ha) (-(b / a))
  convert h2 using 2 with s
  rw [show a * (a⁻¹ * s + -(b / a)) + b = s by field_simp; ring]
  field_simp













end SingularityLab.MatrixODE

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

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FormAlg

variable {b : E →L[ℝ] E →L[ℝ] ℝ} {d : ℕ}



/-- For a unit timelike `T` of a Lorentzian form, an orthonormal frame of `T⊥` (`d = dim − 1`). -/
private theorem exists_orthonormal_perp_timelike (hb : IsLorentzian b) {T : E} (hT : b T T = -1)
    (hdim : Module.finrank ℝ E = d + 1) :
    ∃ e : Fin d → E, (∀ i, b T (e i) = 0) ∧ ∀ i j, b (e i) (e j) = if i = j then 1 else 0 := by
  set φ : E →ₗ[ℝ] ℝ := (b T).toLinearMap
  have hsurj : Function.Surjective φ := fun r => ⟨(-r) • T, by simp [φ, hT]⟩
  have hrank : Module.finrank ℝ (LinearMap.ker φ) = d := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hdim] at h
    omega
  obtain ⟨e, he, hee⟩ := exists_orthonormal_of_posDef hb.1 (LinearMap.ker φ)
    (fun w hw hw0 => hb.pos_of_perp_timelike (by rw [hT]; norm_num) hw hw0) hrank
  exact ⟨e, fun i => he i, hee⟩



variable {T k l : E} {e : Fin d → E}









end FormAlg

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}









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

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}



/-- Initial timelike frame at `γ t₀` from the actual Lorentz signature. -/
private theorem timelike_initial_frame (hdim : Module.finrank ℝ E = d + 1) (γ : ℝ → X) (t₀ : ℝ)
    (hunit : S.gA γ (vel γ) (vel γ) t₀ = -1) :
    ∃ e₀ : Fin d → E,
      (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) ∧
      ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) = if i = j then 1 else 0 :=
  FormAlg.exists_orthonormal_perp_timelike ((S.met (γ t₀)).lorentz _ (S.met_mem_U (γ t₀)))
    hunit hdim

/-- **Parallel transport of an initial timelike frame** to the whole interval. -/
private theorem transport_timelikeFrame {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hunit : S.gA γ (vel γ) (vel γ) t₀ = -1) (e₀ : Fin d → E)
    (hperp₀ : ∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0)
    (hon₀ : ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
      if i = j then 1 else 0) :
    ∃ e : Fin d → ℝ → E, S.IsTimelikeFrameAlong γ e I ∧ ∀ i, e i t₀ = e₀ i := by
  choose e he using fun i => S.exists_parallelAlong hγ ht₀ (e₀ i)
  have hv := hγ.parallel_vel S
  refine ⟨e, ⟨hγ, fun i => (he i).1, fun t ht => (hγ.gA_vel_const S ht ht₀).trans hunit,
    fun t ht i => ?_, fun t ht i j => ?_⟩, fun i => (he i).2⟩
  · rw [IsParallelAlong.gA_const S hγ hv (he i).1 ht ht₀]
    simpa [gA, (he i).2] using hperp₀ i
  · rw [IsParallelAlong.gA_const S hγ (he i).1 (he j).1 ht ht₀]
    simpa [gA, (he i).2, (he j).2] using hon₀ i j

































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG30Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)



/-- the actual curvature term scales by `l²` in the two velocity slots. -/
private theorem riem_smul_smul (M : LorentzMetricC2 E) (x u v w : E) (l : ℝ) :
    M.riem x u (l • v) (l • w) = (l * l) • M.riem x u v w := by
  simp only [LorentzMetricC2.riem, map_smul, smul_apply, smul_sub, smul_add, smul_smul]



end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}























/-- Scaling of the tidal form in the tangent slot. -/
private theorem tidalFormC2_smul_tangent (T a b : E) (k : ℝ) :
    tidalFormC2 M x (k • T) a b = k ^ 2 * tidalFormC2 M x T a b := by
  simp only [tidalFormC2, LorentzSpacetimeC2.riem_smul_smul M x a T T k, map_smul, smul_apply,
    smul_eq_mul]
  ring

/-- Scaling the tangent: `genTensorC2_{kT} = k⁴ genTensorC2_T`. -/
private theorem genTensorC2_smul (T a b c d : E) (k : ℝ) :
    genTensorC2 M x (k • T) a b c d = k ^ 4 * genTensorC2 M x T a b c d := by
  simp only [genTensorC2, tidalFormC2_smul_tangent, map_smul, smul_apply, smul_eq_mul]
  ring

private theorem isGenericVecC2_smul {T : E} {k : ℝ} (hk : k ≠ 0) :
    IsGenericVecC2 M x (k • T) ↔ IsGenericVecC2 M x T := by
  simp only [IsGenericVecC2, genTensorC2_smul]
  constructor
  · rintro ⟨a, b, c, d, h⟩; exact ⟨a, b, c, d, fun h0 => h (by rw [h0, mul_zero])⟩
  · rintro ⟨a, b, c, d, h⟩; exact ⟨a, b, c, d, mul_ne_zero (pow_ne_zero 4 hk) h⟩









/-- The actual `C²` Ricci form is quadratic. -/
private theorem ricci_smul_smul (x v : E) (k : ℝ) :
    M.ricci x (k • v) (k • v) = k ^ 2 * M.ricci x v v := by
  have h : M.riemOp x (k • v) (k • v) = (k * k) • M.riemOp x v v := by
    ext u
    simp only [riemOp_apply, LinearMap.smul_apply]
    exact LorentzSpacetimeC2.riem_smul_smul M x u v v k
  simp only [LorentzMetricC2.ricci, h, map_smul, smul_eq_mul]
  ring

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

private theorem isGenericAtC2_smul {x : X} {v : E} {k : ℝ} (hk : k ≠ 0) :
    IsGenericAtC2 S x (k • v) ↔ IsGenericAtC2 S x v :=
  (S.met x).isGenericVecC2_smul hk











/-- `Ric(γ',γ')` along `γ(c s)` is `c² Ric(γ',γ')(c s)`. -/
private theorem ricA_comp_mul (γ : ℝ → X) (c t : ℝ) :
    S.ricA (fun s => γ (c * s)) t = c ^ 2 * S.ricA γ (c * t) := by
  have hvel : vel (E := E) (fun s => γ (c * s)) t = c • vel (E := E) γ (c * t) := by
    have h := vel_comp_affine_local (E := E) (X := X) γ c 0 t
    simpa using h
  show (S.met (γ (c * t))).ricci (chartAt E (γ (c * t)) (γ (c * t)))
      (vel (fun s => γ (c * s)) t) (vel (fun s => γ (c * s)) t) = c ^ 2 * S.ricA γ (c * t)
  rw [hvel, LorentzMetricC2.ricci_smul_smul]
  rfl



end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}







/-- A complete geodesic is maximal. -/
private theorem isMaximal_of_univ {γ : ℝ → X} (hγ : S.IsSpacetimeGeodesic γ univ) :
    S.IsMaximalSpacetimeGeodesic γ univ :=
  ⟨hγ, fun _ J _ _ _ => subset_univ J⟩

/-- **M1: `C2ActualTimelikeFocusing`.** -/
private theorem __p2m_sourceProof_1f7e16cbee76a913 : C2ActualTimelikeFocusing S := by
  intro d hdim γ hγ hneg hav hgen
  obtain ⟨t₁, hgt⟩ := hgen
  refine ⟨S.isMaximal_of_univ hγ, ?_⟩
  by_contra hno
  push Not at hno
  have hno' : ∀ a b, a < b → ¬ S.IsConjugateAlong γ univ a b := fun a b hab h => hno a b hab h
  have hconst : ∀ t, S.gA γ (vel γ) (vel γ) t = S.gA γ (vel γ) (vel γ) 0 := fun t =>
    hγ.gA_vel_const S (mem_univ t) (mem_univ 0)
  set q := S.gA γ (vel γ) (vel γ) 0 with hq
  have hlt : q < 0 := hneg 0
  set μ := Real.sqrt (-q) with hμdef
  have hμ : 0 < μ := Real.sqrt_pos.2 (by linarith)
  have hμ2 : μ ^ 2 = -q := Real.sq_sqrt (by linarith)
  set γ' : ℝ → X := fun s => γ (μ⁻¹ * s) with hγ'def
  have hG' : S.IsSpacetimeGeodesic γ' univ := by
    have h := hγ.comp_affine' (S := S) (inv_ne_zero hμ.ne') 0
    simpa using h
  have hvel' : ∀ s, vel (E := E) γ' s = μ⁻¹ • vel (E := E) γ (μ⁻¹ * s) := fun s => by
    have h := vel_comp_affine_local (E := E) (X := X) γ μ⁻¹ 0 s
    simpa using h
  have hunit : ∀ t, S.gA γ' (vel γ') (vel γ') t = -1 := fun t => by
    have hc := hconst (μ⁻¹ * t)
    simp only [gA] at hc ⊢
    rw [hvel', map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    show μ⁻¹ * (μ⁻¹ * (S.met (γ (μ⁻¹ * t))).g (chartAt E (γ (μ⁻¹ * t)) (γ (μ⁻¹ * t)))
      (vel γ (μ⁻¹ * t)) (vel γ (μ⁻¹ * t))) = -1
    rw [hc]
    field_simp
    nlinarith
  obtain ⟨e₀, hp, ho⟩ := S.timelike_initial_frame hdim γ' 0 (hunit 0)
  obtain ⟨e, hF, -⟩ := S.transport_timelikeFrame hG' (mem_univ 0) (hunit 0) e₀ hp ho
  have hav' : PlateauAverageNonneg (S.ricA γ') := by
    have h := (plateauAverageNonneg_comp_affine_iff (S.ricA γ) (inv_ne_zero hμ.ne') 0).2 hav
    convert h using 1
    funext s
    rw [hγ'def, S.ricA_comp_mul γ μ⁻¹ s]
    simp
  have hno'' : ∀ a b, a < b → ¬ S.IsConjugateAlong γ' univ a b := by
    intro a b hab hconj
    have hGG : (fun s => γ' (μ * s)) = γ := funext fun s => by
      simp only [hγ'def]; rw [inv_mul_cancel_left₀ hμ.ne']
    have h := (S.conjugateScaleProps γ' univ μ hμ hG').2.2.2 a b hconj
    rw [hGG, preimage_univ] at h
    refine hno' (a / μ) (b / μ) ?_ h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hab (inv_pos.2 hμ)
  have hK := S.tidalA_eq_zero_timelike_avg hF hdim hav' hno'' (μ * t₁)
  have hgen' : IsGenericAtC2 S (γ' (μ * t₁)) (vel γ' (μ * t₁)) := by
    have e1 : μ⁻¹ * (μ * t₁) = t₁ := by field_simp
    rw [hvel', e1, S.isGenericAtC2_smul (inv_ne_zero hμ.ne')]
    simp only [hγ'def, e1]
    exact hgt
  exact (S.isGenericAtC2_iff_tidalA_timelike hF hdim (mem_univ _)).1 hgen' hK



end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_1f7e16cbee76a913) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_1f7e16cbee76a913
