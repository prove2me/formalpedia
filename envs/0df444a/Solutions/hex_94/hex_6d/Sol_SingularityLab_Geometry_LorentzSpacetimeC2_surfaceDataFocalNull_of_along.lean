-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull_of_along
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:45:33.629138+00:00
-- url     : https://prove2.me/submissions/778ab4f7-a4f3-41ce-8b01-3d8979bd91ef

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
import Theorems.hex_7d.hex_a2.Thm_SingularityLab_Geometry_FormAlg_null_dual
import Theorems.hex_44.hex_e1.Thm_SingularityLab_Geometry_LorentzMetricC2_compat_deriv
import Theorems.hex_8a.hex_23.Thm_SingularityLab_Geometry_LorentzMetricC2_riem_pair
import Theorems.hex_dd.hex_47.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_perp
import Theorems.hex_f0.hex_1c.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_sum
import Theorems.hex_2a.hex_83.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_continuousOn_tidalA
import Theorems.hex_8e.hex_2d.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_matrixInit
import Theorems.hex_90.hex_27.Thm_SingularityLab_MatrixODE_matrix_budget_focusing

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




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]



namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}







private theorem sub (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s - B s) (A' - B') t := fun i j => by
  exact (hA i j).fun_sub (hB i j)



private theorem mul (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := fun i j => by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => by
    convert (hA i k).fun_mul (hB k j) using 1

private theorem transpose (hA : HasMDerivAt A A' t) : HasMDerivAt (fun s => (A s)ᵀ) A'ᵀ t :=
  fun i j => hA j i

















end HasMDerivAt

end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}













variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

private theorem _root_.SingularityLab.MatrixODE.HasMDerivAt.congr_deriv {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {X Y : Matrix n n ℝ} (h : HasMDerivAt A X t)
    (e : X = Y) : HasMDerivAt A Y t := e ▸ h





/-- The Wronskian has zero derivative when `K` is symmetric. -/
private theorem wronskian_hasMDerivAt (hA : HasMDerivAt A (P t) t) (hP : HasMDerivAt P (-(K t * A t)) t)
    (hK : (K t)ᵀ = K t) :
    HasMDerivAt (fun s => wronskian (A s) (P s)) 0 t := by
  have h := (hA.transpose.mul hP).sub (hP.transpose.mul hA)
  refine h.congr_deriv ?_
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, hK, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

/-- **Wronskian conservation** on an open connected parameter set. -/
private theorem wronskian_const {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) {s u : ℝ} (hs : s ∈ S) (hu : u ∈ S) :
    wronskian (A s) (P s) = wronskian (A u) (P u) := by
  ext i j
  have hd : ∀ r ∈ S, HasDerivAt (fun r => wronskian (A r) (P r) i j) 0 r := fun r hr => by
    simpa using wronskian_hasMDerivAt (hA r hr) (hP r hr) (hK r hr) i j
  exact hSo.is_const_of_deriv_eq_zero hSc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs hu

















end SingularityLab.MatrixODE

end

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




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section DualFrame

variable {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}





private theorem dualBasis_apply (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (a : Fin (m + 1)) : dualBasis hdual hdim a = b a := by
  simp [dualBasis]

private theorem dual_repr (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (v : E) (a : Fin (m + 1)) :
    (dualBasis hdual hdim).repr v a = B (b' a) v := by
  conv_rhs => rw [← (dualBasis hdual hdim).sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, dualBasis_apply, hdual, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Expansion in a frame with dual frame. -/
private theorem dual_expand (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (v : E) : v = ∑ a, B (b' a) v • b a := by
  conv_lhs => rw [← (dualBasis hdual hdim).sum_repr v]
  simp only [dual_repr, dualBasis_apply]

/-- Trace in a frame with dual frame. -/
private theorem dual_trace (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (f : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E f = ∑ a, B (b' a) (f (b a)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (dualBasis hdual hdim), Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [LinearMap.toMatrix_apply, dual_repr, dualBasis_apply]

end DualFrame

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

section Pointwise

variable {x T k l : E} {e : Fin d → E}

















end Pointwise





























end LorentzMetric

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

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



private theorem riem_antisymm (u v w : E) : M.riem x u v w = -M.riem x v u w := by
  simp only [riem]
  abel

private theorem riem_self (u w : E) : M.riem x u u w = 0 := by
  simp only [riem]
  abel







/-- **Metric antisymmetry**: `g(R(u,v)w,z) + g(w,R(u,v)z) = 0`. -/
private theorem g_riem_antisymm (hx : x ∈ M.U) (u v w z : E) :
    M.g x (M.riem x u v w) z + M.g x w (M.riem x u v z) = 0 := by
  have hsym : fderiv ℝ (fderiv ℝ M.g) x u v w z = fderiv ℝ (fderiv ℝ M.g) x v u w z := by
    rw [(M.contDiffAt_g hx).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v]
  have cduv := M.compat_deriv hx u v w z
  have cdvu := M.compat_deriv hx v u w z
  have c1 := M.compat hx u (M.Γ x v w) z
  have c2 := M.compat hx u w (M.Γ x v z)
  have c3 := M.compat hx v (M.Γ x u w) z
  have c4 := M.compat hx v w (M.Γ x u z)
  simp only [riem, map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  linear_combination (-1 : ℝ) * cduv + cdvu + hsym - c1 - c2 + c3 + c4



/-- `g(T, R(v,T)T) = 0`. -/
private theorem g_riem_tangent (hx : x ∈ M.U) (v T : E) : M.g x T (M.riem x v T T) = 0 := by
  have h := M.g_riem_antisymm hx v T T T
  rw [M.symm hx (M.riem x v T T)] at h
  linarith

/-- `R(Σ c_j v_j, T) T = Σ c_j R(v_j, T) T`. -/
private theorem riem_sum (x T : E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    M.riem x (∑ j ∈ s, c j • v j) T T = ∑ j ∈ s, c j • M.riem x (v j) T T := by
  have h := map_sum (M.riemOp x T T) (fun j => c j • v j) s
  simp only [riemOp_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := (M.riemOp x T T).map_smul (c j) (v j)
  simp only [riemOp_apply] at h2
  exact h2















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

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FormAlg

variable {b : E →L[ℝ] E →L[ℝ] ℝ} {d : ℕ}







variable {T k l : E} {e : Fin d → E}







/-- Expansion of a vector orthogonal to the null `k` of a null frame `(k, l, e)`. -/
private theorem null_expand (hs : IsSymmForm b) (hk : b k k = 0) (hl : b l l = 0)
    (hkl : b k l = -1) (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {v : E} (hv : b k v = 0) :
    v = -b l v • k + ∑ i, b (e i) v • e i := by
  have h := dual_expand (null_dual hs hk hl hkl hke hle hee) hdim v
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simpa [hv, neg_smul] using h

end FormAlg

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}

private theorem isSymmForm_g (hx : x ∈ M.U) : IsSymmForm (M.g x) := (M.lorentz x hx).1



/-- **`tr K = Ric(k,k)`** for the screen `e` of a null frame `(k, l, e)`. -/
private theorem ricci_null (hx : x ∈ M.U) (hk : M.g x k k = 0) (hl : M.g x l l = 0)
    (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) :
    M.ricci x k k = ∑ i, M.g x (e i) (M.riem x (e i) k k) := by
  rw [ricci, dual_trace (FormAlg.null_dual (M.isSymmForm_g hx) hk hl hkl hke hle hee) hdim,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [M.riem_self, M.g_riem_tangent hx]

/-- Symmetry of the tidal form `g(u, R(v,T)T) = g(v, R(u,T)T)` (pair symmetry + antisymmetries). -/
private theorem tidal_form_symm (hx : x ∈ M.U) (u v T : E) :
    M.g x u (M.riem x v T T) = M.g x v (M.riem x u T T) := by
  have h3 := M.g_riem_antisymm hx T u v T
  have h4 : M.riem x T u T = -M.riem x u T T := M.riem_antisymm T u T
  rw [h4, map_neg] at h3
  rw [M.symm hx u, M.riem_pair hx v T T u]
  linarith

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



/-- Frame expansion of the tidal term for `v ⊥ k` (null screen; tangential part drops out). -/
private theorem tidal_expand_null (hx : x ∈ M.U) (hk : M.g x k k = 0) (hl : M.g x l l = 0)
    (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {v : E} (hv : M.g x k v = 0) (w : E) :
    M.g x w (M.riem x v k k) = ∑ i, M.g x (e i) v * M.g x w (M.riem x (e i) k k) := by
  conv_lhs => rw [FormAlg.null_expand (M.isSymmForm_g hx) hk hl hkl hke hle hee hdim hv]
  have hkk : M.riem x k k k = 0 := M.riem_self _ _
  have hadd := (M.riemOp x k k).map_add (-M.g x l v • k) (∑ i, M.g x (e i) v • e i)
  simp only [riemOp_apply, map_smul, hkk, smul_zero, zero_add] at hadd
  rw [hadd, M.riem_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}













/-- `K` is symmetric (pair symmetry of the same `C²` curvature), at every parameter. -/
private theorem tidalA_symm (γ : ℝ → X) (e : Fin d → ℝ → E) (t : ℝ) :
    (S.tidalA γ e t).transpose = S.tidalA γ e t := by
  ext i j
  simp only [Matrix.transpose_apply, tidalA, gA, riemA]
  exact (S.met (γ t)).tidal_form_symm (S.met_mem_U (γ t)) _ _ _



/-- `tr K = Ric(k,k)` (null screen, `finrank E = d + 2`). -/
private theorem tidalA_trace_null {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) {t : ℝ}
    (ht : t ∈ I) : (S.tidalA γ e t).trace = S.ricA γ t := by
  have h := (S.met (γ t)).ricci_null (S.met_mem_U (γ t)) (hF.null t ht) (hF.null_l t ht)
    (hF.cross t ht) (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim
  simp only [ricA, Matrix.trace, Matrix.diag, tidalA, gA, riemA]
  exact h.symm





/-- **`A' = P`** along a space-time geodesic (product rule; parallel frame). -/
private theorem hasMDerivAt_jacobiMatA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hJ : ∀ j, ∀ t ∈ I, AlongDiffAt γ (J j) t) {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t := by
  intro i j
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (he i t ht).1 (hJ j t ht)
  rw [show S.gA γ (S.covDA γ (e i)) (J j) t = 0 by simp [gA, (he i t ht).2], zero_add] at h
  exact h

/-- The derivative of `P_ij` is `−g(e_i, R(J_j,γ')γ')`. -/
private theorem hasDerivAt_jacobiMatA'_entry {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t : ℝ} (ht : t ∈ I) (i j : Fin d) :
    HasDerivAt (fun s => S.jacobiMatA' γ e J s i j)
      (-(S.met (γ t)).g (chartAt E (γ t) (γ t)) (e i t)
        ((S.met (γ t)).riem (chartAt E (γ t) (γ t)) (J j t) (vel γ t) (vel γ t))) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (he i t ht).1 (hJ j t ht).1.2
  rw [show S.gA γ (S.covDA γ (e i)) (S.covDA γ (J j)) t = 0 by simp [gA, (he i t ht).2],
    zero_add] at h
  refine h.congr_deriv ?_
  have heq := eq_neg_of_add_eq_zero_left (hJ j t ht).2
  simp only [gA, heq, map_neg, riemA]



/-- **`P' = −KA`**, null screen branch. -/
private theorem hasMDerivAt_jacobiMatA'_null {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e J : Fin d → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) (hperp : ∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0)
    {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := by
  intro i j
  refine (S.hasDerivAt_jacobiMatA'_entry hF.geod hF.parallel hJ ht i j).congr_deriv ?_
  rw [(S.met (γ t)).tidal_expand_null (S.met_mem_U (γ t)) (hF.null t ht) (hF.null_l t ht)
    (hF.cross t ht) (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim (hperp j t ht)]
  simp only [Matrix.neg_apply, Matrix.mul_apply, tidalA, jacobiMatA, gA, riemA]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _









end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

/-- The tidal trace is continuous on a closed segment inside the parameter set. -/
private theorem continuousOn_tidalA_diag {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ} {a b : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hsub : Icc a b ⊆ I) : ContinuousOn (fun t => (S.tidalA γ e t).trace) (Icc a b) := by
  have he' : ∀ i, ∀ t ∈ I, AlongDiffAt γ (e i) t := fun i t ht => (he i t ht).1
  have htr : (fun t => (S.tidalA γ e t).trace) = fun t => ∑ i, S.tidalA γ e t i i := by
    funext t
    simp only [Matrix.trace, Matrix.diag]
  rw [htr]
  exact continuousOn_finsetSum _ fun i _ => (S.continuousOn_tidalA hγ he' i i).mono hsub















/-- The screen components of a kernel combination of Jacobi columns with `A(t) · c = 0` vanish. -/
private theorem screen_components_zero {γ : ℝ → X} {e J : Fin d → ℝ → E} {c : Fin d → ℝ} {t : ℝ}
    (hAc : ∀ i, ∑ j, c j * S.jacobiMatA γ e J t i j = 0) (i : Fin d) :
    S.gA γ (e i) (fun τ => ∑ j, c j • J j τ) t = 0 := by
  simpa only [jacobiMatA, gA, map_sum, map_smul, smul_eq_mul] using hAc i

/-- `A(t₀) = 1`, `P(t₀) = B₀` with `B₀ᵀ = B₀` has zero Wronskian at every parameter. -/
private theorem wronskian_zero_surface {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ} {t₀ : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (ht₀ : t₀ ∈ I)
    (hA : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t)
    (hP : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t)
    (hA0 : S.jacobiMatA γ e J t₀ = 1) {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀ᵀ = B₀)
    (hP0 : S.jacobiMatA' γ e J t₀ = B₀) {t : ℝ} (ht : t ∈ I) :
    wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0 := by
  rw [wronskian_const hγ.1 hγ.2.1 hA hP (fun s _ => S.tidalA_symm γ e s) ht ht₀, hA0, hP0,
    wronskian, Matrix.transpose_one, Matrix.one_mul, hB₀, Matrix.mul_one, sub_self]

/-- **Surface-type null focal point** from the budget. -/
private theorem __p2m_sourceProof_eb05964bfbdf4343 {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e : Fin d → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) (hd : 0 < d)
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀ᵀ = B₀) {t₀ t₂ κ : ℝ} {α : ℝ → ℝ}
    (ht₀ : t₀ ∈ I) (hsub : Icc t₀ t₂ ⊆ I) (hθ₀ : B₀.trace = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₀ t₂)) (hα_nonneg : ∀ t ∈ Icc t₀ t₂, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₀ t₂, -(d * α t) ≤ S.ricA γ t)
    (hbudget : ∫ t in t₀..t₂, α t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₂, α t) * (t₂ - t₀)) :
    ∃ t₁ ∈ Ioc t₀ t₂, IsNullFocalForData S γ I e B₀ t₀ t₁ := by
  have hγ := hF.geod
  obtain ⟨J, hJ, hp, hJ0, hP0v, hA0, hP0'⟩ :=
    S.matrixInit hγ ht₀ (hF.perp_k t₀ ht₀) (hF.orthonormal t₀ ht₀) 1 B₀
  have hJ0' : ∀ j, J j t₀ = e j t₀ := fun j => by
    rw [hJ0]
    simp [Matrix.one_apply]
  have hA : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA hγ hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
  have hP : ∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA'_null hF hdim hJ (fun j t ht => (hp j t ht).1) ht
  have hdet : (S.jacobiMatA γ e J t₀).det ≠ 0 := by rw [hA0, Matrix.det_one]; exact one_ne_zero
  have ht₂le : t₀ ≤ t₂ := by
    by_contra h
    push Not at h
    have hpos : 0 < κ - ∫ t in t₀..t₂, α t := by linarith
    nlinarith
  have hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 :=
    wronskian_zero_surface S hγ ht₀ hA hP hA0 hB₀ hP0' ht₀
  have hθ : theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = -(d * κ) := by
    have hinv : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
    rw [hA0, hP0']
    simp only [theta, expTensor, hinv, Matrix.mul_one]
    exact hθ₀
  obtain ⟨t₁, ht₁, hz⟩ := matrix_budget_focusing (S := I) (t₀ := t₀) (t₁ := t₂)
    hγ.1 hγ.2.1 hd hsub hA hP (fun t _ => S.tidalA_symm γ e t)
    (S.continuousOn_tidalA_diag hγ hF.parallel hsub) hdet hW hθ hα_cont hα_nonneg
    (fun t ht => by rw [S.tidalA_trace_null hF hdim (hsub ht)]; exact hRic t ht) hbudget hlen
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  have hJt₀ : (∑ j, c j • J j t₀) = ∑ j, c j • e j t₀ := by simp only [hJ0']
  have hcov : S.covDA γ (fun τ => ∑ j, c j • J j τ) t₀ = ∑ i, (B₀ *ᵥ c) i • e i t₀ := by
    rw [hDs t₀ ht₀]
    simp only [hP0v, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]
    exact congrArg (· • e i t₀) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h1 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0 := fun j => (hp j t₀ ht₀).1
  have h2 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0 := fun j => (hp j t₀ ht₀).2
  have hp0 : S.gA γ (vel γ) (fun τ => ∑ j, c j • J j τ) t₀ = 0 := by
    simp only [gA] at h1 ⊢
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h1 j, smul_zero]
  have hp1 : S.gA γ (vel γ) (S.covDA γ (fun τ => ∑ j, c j • J j τ)) t₀ = 0 := by
    simp only [gA] at h2 ⊢
    rw [hDs t₀ ht₀, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h2 j, smul_zero]
  have ht₁I : t₁ ∈ I := hsub ⟨ht₁.1.le, ht₁.2⟩
  have hperp := (IsJacobiAlong.perp S hγ hJs ht₀ hp0 hp1 ht₁I).1
  have hscr : ∀ i, S.gA γ (e i) (fun τ => ∑ j, c j • J j τ) t₁ = 0 := fun i =>
    screen_components_zero S (fun i => by
      have := congrFun hAc i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _) i
  have hon := hF.orthonormal t₁ ht₁I
  have hnull := hF.null t₁ ht₁I
  have hll := hF.null_l t₁ ht₁I
  have hkl := hF.cross t₁ ht₁I
  have hke := hF.perp_k t₁ ht₁I
  have hle := hF.perp_l t₁ ht₁I
  simp only [gA] at hperp hon hnull hll hkl hke hle hscr
  refine ⟨t₁, ht₁, ht₀, ht₁I, ht₁.1, c, fun τ => ∑ j, c j • J j τ, hc, hJs, hJt₀, hcov, ?_,
    -(((S.met (γ t₁)).g (chartAt E (γ t₁) (γ t₁))) (l t₁) (∑ j, c j • J j t₁)), ?_⟩
  · intro t ht
    exact (IsJacobiAlong.perp S hγ hJs ht₀ hp0 hp1 ht).1
  · have hsum0 : ∀ i, ((S.met (γ t₁)).g (chartAt E (γ t₁) (γ t₁))) (e i t₁)
        (∑ j, c j • J j t₁) = 0 := fun i => by simpa [gA] using hscr i
    set β := -(((S.met (γ t₁)).g (chartAt E (γ t₁) (γ t₁))) (l t₁) (∑ j, c j • J j t₁)) with hβ
    change (∑ j, c j • J j t₁) = β • vel γ t₁
    rw [FormAlg.null_expand (v := ∑ j, c j • J j t₁)
      ((S.met (γ t₁)).isSymmForm_g (S.met_mem_U (γ t₁))) hnull hll hkl
      hke hle hon hdim (by simpa using hperp)]
    simp only [hsum0, zero_smul, Finset.sum_const_zero, add_zero, hβ]







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_eb05964bfbdf4343) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_eb05964bfbdf4343
