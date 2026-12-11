-- Prove2me | solution 1 for SingularityLab.Geometry.SG39Spec.head_piece
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:23:19.090422+00:00
-- url     : https://prove2.me/submissions/f9682e2f-b924-4278-996c-7a7d21268ea3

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
import Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec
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
import Definitions.hex_91.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_ChartCausal
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_d0.hex_da.Def_SingularityLab_C2ProofContext_Geometry_ExpMap
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_da.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_GeodesicFlow
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_94.hex_ad.Def_SingularityLab_C2ProofContext_Geometry_LocalCausal
import Definitions.hex_0c.hex_df.Def_SingularityLab_C2ProofContext_Geometry_LocalCausalChart
import Definitions.hex_17.hex_40.Def_SingularityLab_C2ProofContext_Geometry_LocalNormal
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_53.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_NullNormalPair
import Definitions.hex_69.hex_1c.Def_SingularityLab_C2ProofContext_Geometry_NullSurface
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
import Definitions.hex_c7.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_a8.hex_20.Def_SingularityLab_C2ProofContext_Geometry_SG35Chart
import Definitions.hex_71.hex_cd.Def_SingularityLab_C2ProofContext_Geometry_SG35Head
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_5c.hex_a2.Def_SingularityLab_C2ProofContext_Geometry_SG36Spec
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec
import Definitions.hex_50.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG39Main
import Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_22.hex_93.Thm_SingularityLab_Geometry_LorentzMetricC2_ChartMapC3_riem_pullback
import Theorems.hex_18.hex_46.Thm_SingularityLab_Geometry_LorentzMetricC2_sg35_second_var_algebra
import Theorems.hex_05.hex_87.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_contDiffAt_radialZeta
import Theorems.hex_96.hex_f3.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rep_covDA
import Theorems.hex_e3.hex_b4.Thm_SingularityLab_Geometry_SG35Chart_exists_box
import Theorems.hex_1b.hex_71.Thm_SingularityLab_Geometry_SG35Spec_joinCorr_props
import Theorems.hex_2c.hex_36.Thm_SingularityLab_Geometry_SG35Spec_startCorr_props
import Theorems.hex_60.hex_8f.Thm_SingularityLab_Geometry_SG39Spec_famDensity_chart_ev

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
namespace SingularityLab.Geometry.PW
end SingularityLab.Geometry.PW
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.PlaneWave
end SingularityLab.Geometry.PlaneWave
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
namespace SingularityLab.Geometry.SG32Spec
end SingularityLab.Geometry.SG32Spec
namespace SingularityLab.Geometry.SG33Spec
end SingularityLab.Geometry.SG33Spec
namespace SingularityLab.Geometry.SG34Spec
end SingularityLab.Geometry.SG34Spec
namespace SingularityLab.Geometry.SG35Chart
end SingularityLab.Geometry.SG35Chart
namespace SingularityLab.Geometry.SG35Spec
end SingularityLab.Geometry.SG35Spec
namespace SingularityLab.Geometry.SG36Spec
end SingularityLab.Geometry.SG36Spec
namespace SingularityLab.Geometry.SG37Spec
end SingularityLab.Geometry.SG37Spec
namespace SingularityLab.Geometry.SG38Spec
end SingularityLab.Geometry.SG38Spec
namespace SingularityLab.Geometry.SG39Spec
end SingularityLab.Geometry.SG39Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.ForwardHalfPlateauAverage
end SingularityLab.MatrixODE.ForwardHalfPlateauAverage
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
end SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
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
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch
namespace SingularityLab.Geometry.LorentzMetric.UNData
end SingularityLab.Geometry.LorentzMetric.UNData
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
namespace SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetime.C1At
end SingularityLab.Geometry.LorentzSpacetime.C1At
namespace SingularityLab.Geometry.LorentzSpacetime.CCone
end SingularityLab.Geometry.LorentzSpacetime.CCone
namespace SingularityLab.Geometry.LorentzSpacetime.CLIn
end SingularityLab.Geometry.LorentzSpacetime.CLIn
namespace SingularityLab.Geometry.LorentzSpacetime.Caus
end SingularityLab.Geometry.LorentzSpacetime.Caus
namespace SingularityLab.Geometry.LorentzSpacetime.CausLen
end SingularityLab.Geometry.LorentzSpacetime.CausLen
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover
end SingularityLab.Geometry.LorentzSpacetime.CausalCover
namespace SingularityLab.Geometry.LorentzSpacetime.Chain
end SingularityLab.Geometry.LorentzSpacetime.Chain
namespace SingularityLab.Geometry.LorentzSpacetime.ChartC
end SingularityLab.Geometry.LorentzSpacetime.ChartC
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.ChartT
end SingularityLab.Geometry.LorentzSpacetime.ChartT
namespace SingularityLab.Geometry.LorentzSpacetime.Chron
end SingularityLab.Geometry.LorentzSpacetime.Chron
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg
end SingularityLab.Geometry.LorentzSpacetime.GSeg
namespace SingularityLab.Geometry.LorentzSpacetime.HyperData
end SingularityLab.Geometry.LorentzSpacetime.HyperData
namespace SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
end SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzSpacetime.IsAchronal
end SingularityLab.Geometry.LorentzSpacetime.IsAchronal
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
end SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
end SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetime.IsPiece
end SingularityLab.Geometry.LorentzSpacetime.IsPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart
end SingularityLab.Geometry.LorentzSpacetime.LCChart
namespace SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
end SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.PW
end SingularityLab.Geometry.LorentzSpacetime.PW
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.PastRay
end SingularityLab.Geometry.LorentzSpacetime.PastRay
namespace SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.ScreenData
end SingularityLab.Geometry.LorentzSpacetime.ScreenData
namespace SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
end SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
namespace SingularityLab.Geometry.LorentzSpacetime.TCone
end SingularityLab.Geometry.LorentzSpacetime.TCone
namespace SingularityLab.Geometry.LorentzSpacetime.TL
end SingularityLab.Geometry.LorentzSpacetime.TL
namespace SingularityLab.Geometry.LorentzSpacetime.TLs
end SingularityLab.Geometry.LorentzSpacetime.TLs
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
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
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
namespace SingularityLab.Geometry.LorentzMetric.UNData.mk
end SingularityLab.Geometry.LorentzMetric.UNData.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
end SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
namespace SingularityLab.Geometry.LorentzSpacetime.Chain.mk
end SingularityLab.Geometry.LorentzSpacetime.Chain.mk
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
end SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
end SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}









private theorem contDiffOn_fderiv_g : ContDiffOn ℝ 1 (fderiv ℝ M.g) M.U :=
  fun _ hx => (M.contDiffAt_fderiv_g hx).contDiffWithinAt



variable [FiniteDimensional ℝ E]

















private theorem contDiffOn_Γ : ContDiffOn ℝ 1 M.Γ M.U :=
  fun _ hx => (M.contDiffAt_Γ hx).contDiffWithinAt

private theorem differentiableAt_Γ (hx : x ∈ M.U) : DifferentiableAt ℝ M.Γ x :=
  (M.contDiffAt_Γ hx).differentiableAt (by simp)



/-- `DΓ` is continuous at every point of `U`. -/
private theorem continuousAt_fderiv_Γ (hx : x ∈ M.U) : ContinuousAt (fderiv ℝ M.Γ) x :=
  (M.contDiffAt_Γ hx).continuousAt_fderiv (by simp)

private theorem continuousOn_fderiv_Γ : ContinuousOn (fderiv ℝ M.Γ) M.U :=
  fun _ hx => (M.continuousAt_fderiv_Γ hx).continuousWithinAt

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



/-- The Riemann tensor only depends on the metric near the point. -/
private theorem riem_eq_of_eqOn {M₁ M₂ : LorentzMetricC2 E} {W : Set E} (hW : IsOpen W)
    (h : EqOn M₁.g M₂.g W) {x : E} (hx : x ∈ W) (u v w : E) :
    M₁.riem x u v w = M₂.riem x u v w := by
  have hΓ : EqOn M₁.Γ M₂.Γ W := fun y hy => Γ_eq_of_eqOn hW h hy
  have hd : fderiv ℝ M₁.Γ x = fderiv ℝ M₂.Γ x :=
    Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hW.mem_nhds hx) hΓ)
  simp only [riem, hd, hΓ hx]













end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)









/-- **Chart-change law for the Riemann tensor.** -/
private theorem riem_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) (u v w : E) :
    fderiv ℝ (transition e e') y ((S.metric e he).riem y u v w) =
      (S.metric e' he').riem (transition e e' y) (fderiv ℝ (transition e e') y u)
        (fderiv ℝ (transition e e') y v) (fderiv ℝ (transition e e') y w) := by
  rw [← LorentzMetricC2.riem_eq_of_eqOn (transition e e').open_source
    (S.transitionChart_pullback_g he he') hy]
  exact (S.transitionChart he he').riem_pullback hy u v w













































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

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)







/-- **Representative independence of the pairing.** -/
private theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)

private theorem riem_trD {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (u v w : E) :
    trD e e' x ((S.metric e he).riem (e x) u v w) =
      (S.metric e' he').riem (e' x) (trD e e' x u) (trD e e' x v) (trD e e' x w) := by
  have h := S.riem_transition he he' (mem_transition_source hx hx') u v w
  rw [transition_apply_chart hx] at h
  exact h

/-- **Representative independence of the curvature.** -/
private theorem riemA_chart {γ : ℝ → X} {U V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    rep e γ (S.riemA γ U V W) t =
      (S.metric e he).riem (e (γ t)) (rep e γ U t) (rep e γ V t) (rep e γ W t) :=
  S.riem_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (U t) (V t) (W t)









































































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

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]











private theorem C1Along.alongDiffAt {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} (hV : C1Along γ V I) {t : ℝ}
    (ht : t ∈ I) : AlongDiffAt γ V t :=
  (hV t ht).differentiableAt (by norm_num)



namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}



















end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}





































private theorem normalGeo_spec :
    (0 : ℝ) ∈ normalDom S σ ℓ u₀ ∧ normalGeo S σ ℓ u₀ 0 = σ u₀ ∧
      vel (E := E) (normalGeo S σ ℓ u₀) 0 = ℓ u₀ ∧
      S.IsMaximalSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  let hm := S.maxGeo_spec (σ u₀) (ℓ u₀) 0
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩













































end SG32Spec

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace LorentzMetricC2

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : LorentzMetricC2 E) {x : E}





private theorem sg35_hasDerivAt_gUU {p u : ℝ → E} {p' u' : E} {s : ℝ} (hx : p s ∈ M.U)
    (hp : HasDerivAt p p' s) (hu : HasDerivAt u u' s) :
    HasDerivAt (fun r => M.g (p r) (u r) (u r))
      (fderiv ℝ M.g (p s) p' (u s) (u s) + 2 * M.g (p s) u' (u s)) s := by
  have hg : HasDerivAt (fun r => M.g (p r)) (fderiv ℝ M.g (p s) p') s :=
    (M.differentiableAt_g hx).hasFDerivAt.comp_hasDerivAt s hp
  have h := (hg.clm_apply hu).clm_apply hu
  refine h.congr_deriv ?_
  simp only [_root_.add_apply]
  rw [M.symm hx (u s) u']
  ring

private theorem sg35_hasDerivAt_e1 {p q u v : ℝ → E} {p' q' u' v' : E} {s : ℝ} (hx : p s ∈ M.U)
    (hp : HasDerivAt p p' s) (hq : HasDerivAt q q' s) (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => fderiv ℝ M.g (p r) (q r) (u r) (u r) + 2 * M.g (p r) (v r) (u r))
      (fderiv ℝ (fderiv ℝ M.g) (p s) p' (q s) (u s) (u s) + fderiv ℝ M.g (p s) q' (u s) (u s) +
        2 * fderiv ℝ M.g (p s) (q s) u' (u s) +
        2 * (fderiv ℝ M.g (p s) p' (v s) (u s) + M.g (p s) v' (u s) + M.g (p s) (v s) u')) s := by
  have hDg : HasDerivAt (fun r => fderiv ℝ M.g (p r)) (fderiv ℝ (fderiv ℝ M.g) (p s) p') s :=
    ((M.contDiffAt_fderiv_g hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hp
  have hg : HasDerivAt (fun r => M.g (p r)) (fderiv ℝ M.g (p s) p') s :=
    (M.differentiableAt_g hx).hasFDerivAt.comp_hasDerivAt s hp
  have h1 := ((hDg.clm_apply hq).clm_apply hu).clm_apply hu
  have h2 := ((hg.clm_apply hv).clm_apply hu).const_mul 2
  refine (h1.add h2).congr_deriv ?_
  simp only [_root_.add_apply]
  rw [M.Dg_symm hx (q s) (u s) u']
  ring

end LorentzMetricC2

namespace SG35Chart

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]





private theorem hasDerivAt_phi_t {G T V V' K₀ K₁ : ℝ → E} {τ s t : ℝ} (hG : HasDerivAt G (T t) t)
    (hV : HasDerivAt V (V' t) t) :
    HasDerivAt (fun r => phi G V K₀ K₁ τ s r) (uvel T V' K₀ K₁ τ s t) t := by
  have h3 : HasDerivAt (fun r : ℝ => (1 - r / τ) • K₀ s) ((-(1 / τ)) • K₀ s) t := by
    have := (((hasDerivAt_id t).div_const τ).const_sub 1).smul_const (K₀ s)
    exact this.congr_deriv (by simp)
  have h4 : HasDerivAt (fun r : ℝ => (r / τ) • K₁ s) ((1 / τ) • K₁ s) t := by
    have := ((hasDerivAt_id t).div_const τ).smul_const (K₁ s)
    exact this.congr_deriv (by simp)
  refine (((hG.add (hV.const_smul s)).add h3).add h4).congr_deriv ?_
  simp only [uvel, smul_sub, neg_smul]
  abel





end SG35Chart

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG35Spec

open ContinuousLinearMap Filter Topology Set SG31Spec SG32Spec SG33Spec SG34Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- An open set of parameters containing `[0, τ]` contains `[−η, τ + η]`. -/
private theorem exists_Icc_sub {A : Set ℝ} (hA : IsOpen A) {τ : ℝ} (hτ : 0 ≤ τ) (hsub : Icc 0 τ ⊆ A) :
    ∃ η > 0, Icc (-η) (τ + η) ⊆ A := by
  obtain ⟨η, hη, hbox⟩ := SG35Chart.exists_box (O := (univ : Set ℝ) ×ˢ A)
    (isOpen_univ.prod hA) hτ fun t ht => ⟨mem_univ _, hsub ht⟩
  exact ⟨η, hη, fun t ht => (hbox 0 ⟨by linarith, hη.le⟩ t ht).2⟩

variable {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}





private theorem rep_zero_normal (S : LorentzSpacetimeC2 E X) (V : ℝ → E) :
    rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V 0 = V 0 := by
  simp only [rep, (normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)).2.1]
  rw [trD_self (mem_chart_source E (σ u₀))]
  rfl









end SG35Spec

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG39Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec SG38Spec LorentzSpacetimeC2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]







private theorem coeffs_of_expr {S : LorentzSpacetimeC2 E X} {c : ℝ → ℝ → X} {t Q₁ Q₂ : ℝ} {F D₁ : ℝ → ℝ}
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt F (D₁ s) s) (h2 : D₁ 0 = Q₁) (h3 : HasDerivAt D₁ Q₂ 0)
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), famDensity S c s t = F s) : HasFamCoeffs S c t Q₁ Q₂ := by
  refine ⟨D₁, ?_, h2, h3⟩
  filter_upwards [h1, hc.eventually_nhds] with s hs hcs
  exact hs.congr_of_eventuallyEq hcs



private theorem chart_coeffs (M : LorentzMetricC2 E) {p u p1 u1 : ℝ → E} {p2 u2 : E}
    (hx : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ M.U)
    (hp : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt p (p1 s) s)
    (hu : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt u (u1 s) s)
    (hp1 : HasDerivAt p1 p2 0) (hu1 : HasDerivAt u1 u2 0) :
    ∃ D₁ : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => M.g (p r) (u r) (u r)) (D₁ s) s) ∧
      D₁ 0 = fderiv ℝ M.g (p 0) (p1 0) (u 0) (u 0) + 2 * M.g (p 0) (u1 0) (u 0) ∧
      HasDerivAt D₁ (chartQ M (p 0) (p1 0) p2 (u 0) (u1 0) u2) 0 := by
  refine ⟨fun s => fderiv ℝ M.g (p s) (p1 s) (u s) (u s) + 2 * M.g (p s) (u1 s) (u s), ?_, rfl, ?_⟩
  · filter_upwards [hx, hp, hu] with s hxs hps hus
    exact M.sg35_hasDerivAt_gUU hxs hps hus
  · exact M.sg35_hasDerivAt_e1 hx.self_of_nhds hp.self_of_nhds hp1 hu.self_of_nhds hu1

































set_option maxHeartbeats 2000000 in
private theorem __p2m_sourceProof_645df7b9df85029f (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀))
    (hV0 : V 0 = surfTan σ u₀ w) (hτ : 0 < τ) (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) :
    ∃ hd : ℝ → ℝ,
      (∀ t ∈ Icc 0 τ, HasDerivAt (headPair S σ ℓ u₀ w V τ) (hd t) t) ∧
      ContinuousOn hd (Icc 0 τ) ∧
      headPair S σ ℓ u₀ w V τ 0 = nullSecondFF S σ ℓ u₀ w w ∧
      headPair S σ ℓ u₀ w V τ τ = 0 ∧
      ∀ t ∈ Ioo 0 τ, HasFamCoeffs S (fun s r => headVar S σ ℓ u₀ w V τ s r) t
        (2 * S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) V)
          (vel (normalGeo S σ ℓ u₀)) t)
        (2 * (S.indexDensity (normalGeo S σ ℓ u₀) V t + hd t)) := by
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set D := normalDom S σ ℓ u₀ with hDdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  set M := S.metric c hc with hMdef
  obtain ⟨h0D, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ : S.IsSpacetimeGeodesic γ D := hmax.1
  have hIccD : Icc 0 τ ⊆ D := hγ.2.1.Icc_subset h0D hτD
  have hγc : ContinuousOn γ D := fun t ht => (hγ.continuousAt S ht).continuousWithinAt
  obtain ⟨η, hη, hηA⟩ := exists_Icc_sub (hγc.isOpen_inter_preimage hγ.1 c.open_source) hτ.le
    (fun t ht => ⟨hIccD ht, hsrc t ht⟩)
  set I := Ioo (-η) (τ + η) with hIdef
  have hIA : ∀ t ∈ I, t ∈ D ∧ γ t ∈ c.source := fun t ht => hηA (Ioo_subset_Icc_self ht)
  have hGgeo : M.IsGeodesic (fun t => c (γ t)) I :=
    hγ.chart S hc isOpen_Ioo isPreconnected_Ioo ⟨0, by constructor <;> linarith⟩
      (fun t ht => (hIA t ht).1) (fun t ht => (hIA t ht).2)
  have hVc : ∀ t ∈ I, ContDiffAt ℝ 1 (rep c γ V) t := fun t ht =>
    (S.contDiffAt_radialZeta hγ hV hc (hIA t ht).1 (hIA t ht).2).snd
  have hVcOn : ContDiffOn ℝ 1 (rep c γ V) I := fun t ht => (hVc t ht).contDiffWithinAt
  have hV'c : ContinuousOn (deriv (rep c γ V)) I :=
    hVcOn.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨ρ₀, hρ₀, hK0, -, hK00, hK01⟩ := startCorr_props S hσ w
  obtain ⟨ε₁, hε₁, hK1, hK1d0, hq0⟩ := joinCorr_props S (γ := γ) (τ := τ) hc
    (hsrc τ ⟨hτ.le, le_rfl⟩) V
  set qc : ℝ → E := fun r => c (S.radialVar γ V r τ) with hqcdef
  set ρ := min ρ₀ ε₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hε₁
  have h0ρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hρ₀' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ρ₀) ρ₀ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hε₁' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ε₁) ε₁ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  set K₀ : ℝ → E := startCorr (E := E) σ u₀ w with hK₀def
  set K₁ : ℝ → E := joinCorr S σ ℓ u₀ V τ with hK₁def
  set K₀' : ℝ → E := fun s => fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) w - surfTan σ u₀ w
    with hK₀'def
  set K₁' : ℝ → E := fun s => deriv qc s - rep c γ V τ with hK₁'def
  set k0 : E := fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + (0 : ℝ) • w) w w with hk0def
  set k1 : E := -M.Γ (qc 0) (deriv qc 0) (deriv qc 0) with hk1def
  have hK1' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁ (K₁' s) s := fun s hs => by
    have h := ((hK1 s (hε₁' s hs)).2.2.1.sub_const (c (γ τ))).sub
      ((hasDerivAt_id s).smul_const (rep c γ V τ))
    exact h.congr_deriv (by simp [hK₁'def])
  have hK1'' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁' (-M.Γ (qc s) (deriv qc s) (deriv qc s)) s :=
    fun s hs => (hK1 s (hε₁' s hs)).2.2.2.sub_const _
  have hK0' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀ (K₀' s) s := fun s hs => (hK0 s (hρ₀' s hs)).2.1
  have hK0'' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀'
      (fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + s • w) w w) s :=
    fun s hs => (hK0 s (hρ₀' s hs)).2.2
  have hK1z : K₁ 0 = 0 := by
    simp only [hK₁def, joinCorr, zero_smul, sub_zero]
    rw [hq0, sub_self]
  have hK1d0' : K₁' 0 = 0 := by simp only [hK₁'def]; rw [hK1d0, sub_self]
  have hρnb : Ioo (-ρ) ρ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hρ
  have hdd0 : deriv (deriv K₀) 0 = k0 := by
    have hev : deriv K₀ =ᶠ[𝓝 0] K₀' :=
      Filter.mem_of_superset hρnb fun s hs => (hK0' s hs).deriv
    rw [hev.deriv_eq]
    exact (hK0'' 0 h0ρ).deriv
  have hdd1 : deriv (deriv K₁) 0 = k1 := by
    have hev : deriv K₁ =ᶠ[𝓝 0] K₁' :=
      Filter.mem_of_superset hρnb fun s hs => (hK1' s hs).deriv
    rw [hev.deriv_eq]
    exact (hK1'' 0 h0ρ).deriv
  -- the base data in the chart
  set G : ℝ → E := fun t => c (γ t) with hGdef
  set T : ℝ → E := deriv G with hTdef
  set Vc : ℝ → E := rep c γ V with hVcdef
  set V' : ℝ → E := deriv Vc with hV'def
  have hGU : ∀ t ∈ I, G t ∈ M.U := fun t ht => hGgeo.mem_U t ht
  have hG : ∀ t ∈ I, HasDerivAt G (T t) t := fun t ht => hGgeo.hasDerivAt t ht
  have hT : ∀ t ∈ I, HasDerivAt T (-M.Γ (G t) (T t) (T t)) t := fun t ht => hGgeo.hasDerivAt_deriv t ht
  have hVd : ∀ t ∈ I, HasDerivAt Vc (V' t) t := fun t ht =>
    ((hVc t ht).differentiableAt one_ne_zero).hasDerivAt
  have cG : ContinuousOn G I := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have cT : ContinuousOn T I := fun t ht => (hT t ht).continuousAt.continuousWithinAt
  have cV : ContinuousOn Vc I := fun t ht => (hVd t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn M.g M.U := M.c2.continuousOn
  have cDg : ContinuousOn (fderiv ℝ M.g) M.U := M.contDiffOn_fderiv_g.continuousOn
  have cgG : ContinuousOn (fun t => M.g (G t)) I := cg.comp cG hGU
  have cDgG : ContinuousOn (fun t => fderiv ℝ M.g (G t)) I := cDg.comp cG hGU
  have cΓG : ContinuousOn (fun t => M.Γ (G t)) I := M.contDiffOn_Γ.continuousOn.comp cG hGU
  have cDΓG : ContinuousOn (fun t => fderiv ℝ M.Γ (G t)) I := M.continuousOn_fderiv_Γ.comp cG hGU
  -- `A`, `A′`, `h′`
  set κ : ℝ → E := fun t => (1 - t / τ) • k0 + (t / τ) • k1 with hκdef
  set κ' : E := (1 / τ) • (k1 - k0) with hκ'def
  set A : ℝ → E := fun t => κ t + M.Γ (G t) (Vc t) (Vc t) with hAdef
  set A' : ℝ → E := fun t => κ' + fderiv ℝ M.Γ (G t) (T t) (Vc t) (Vc t) +
    M.Γ (G t) (V' t) (Vc t) + M.Γ (G t) (Vc t) (V' t) with hA'def
  set hd : ℝ → ℝ := fun t => fderiv ℝ M.g (G t) (T t) (A t) (T t) + M.g (G t) (A' t) (T t) +
    M.g (G t) (A t) (-M.Γ (G t) (T t) (T t)) with hhddef
  have hPair : headPair S σ ℓ u₀ w V τ = fun t => M.g (G t) (A t) (T t) := by
    funext t
    simp only [headPair, headAcc]
    rw [← hK₀def, ← hK₁def, hdd0, hdd1]
    rfl
  have dκ : ∀ t, HasDerivAt κ κ' t := fun t => by
    have h3 := (((hasDerivAt_id t).div_const τ).const_sub 1).smul_const k0
    have h4 := ((hasDerivAt_id t).div_const τ).smul_const k1
    refine (h3.add h4).congr_deriv ?_
    simp only [hκ'def, smul_sub, neg_smul]
    simp
    abel
  have dA : ∀ t ∈ I, HasDerivAt A (A' t) t := fun t ht => by
    have hΓ : HasDerivAt (fun r => M.Γ (G r)) (fderiv ℝ M.Γ (G t) (T t)) t :=
      (M.differentiableAt_Γ (hGU t ht)).hasFDerivAt.comp_hasDerivAt t (hG t ht)
    refine ((dκ t).add ((hΓ.clm_apply (hVd t ht)).clm_apply (hVd t ht))).congr_deriv ?_
    simp only [hA'def, _root_.add_apply]
    abel
  have dh : ∀ t ∈ I, HasDerivAt (fun t => M.g (G t) (A t) (T t)) (hd t) t := fun t ht => by
    have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (T t)) t :=
      (M.differentiableAt_g (hGU t ht)).hasFDerivAt.comp_hasDerivAt t (hG t ht)
    refine ((hg.clm_apply (dA t ht)).clm_apply (hT t ht)).congr_deriv ?_
    simp only [hhddef, _root_.add_apply]
  have cκ : ContinuousOn κ I := fun t _ => (dκ t).continuousAt.continuousWithinAt
  have cA : ContinuousOn A I := cκ.add ((cΓG.clm_apply cV).clm_apply cV)
  have cA' : ContinuousOn A' I :=
    (((continuousOn_const.add (((cDΓG.clm_apply cT).clm_apply cV).clm_apply cV)).add
      ((cΓG.clm_apply hV'c).clm_apply cV)).add ((cΓG.clm_apply cV).clm_apply hV'c))
  have chd : ContinuousOn hd I :=
    ((((cDgG.clm_apply cT).clm_apply cA).clm_apply cT).add ((cgG.clm_apply cA').clm_apply cT)).add
      ((cgG.clm_apply cA).clm_apply ((cΓG.clm_apply cT).clm_apply cT).neg)
  have hIcc : Icc 0 τ ⊆ I := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hTc : ∀ t ∈ I, T t = rep c γ (vel γ) t := fun t ht =>
    deriv_chart (hγ.curveDiffAt S (hIA t ht).1) hc (hIA t ht).2
  refine ⟨hd, fun t ht => by rw [hPair]; exact dh t (hIcc ht), chd.mono hIcc, ?_, ?_, ?_⟩
  · -- start value
    have hγ0' : γ 0 = σ u₀ := hγ0
    have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    have hT0 : T 0 = ℓ u₀ := by
      rw [hTc 0 h0I, rep_zero_normal, hv0]
    have hA0 : A 0 = k0 + M.Γ (G 0) (Vc 0) (Vc 0) := by
      simp [hAdef, hκdef]
    rw [hPair]
    show M.g (G 0) (A 0) (T 0) = _
    rw [hA0, hT0]
    simp only [hGdef, hVcdef, hk0def]
    rw [rep_zero_normal, hV0, hγ0', zero_smul, add_zero]
    unfold nullSecondFF gBase
    exact M.symm (S.met_mem_U (σ u₀)) _ _
  · -- junction value
    have hqc0 : qc 0 = G τ := by simp only [hqcdef, hGdef]; rw [hq0]
    have hAτ : A τ = 0 := by
      simp only [hAdef, hκdef, hk1def, div_self hτ.ne', sub_self, zero_smul, one_smul, zero_add]
      rw [hqc0, hK1d0]
      simp [hVcdef]
    rw [hPair]
    show M.g (G τ) (A τ) (T τ) = 0
    rw [hAτ, map_zero, zero_apply]
  · -- pointwise coefficients on the open head piece
    intro t ht
    have htI : t ∈ I := hIcc (Ioo_subset_Icc_self ht)
    set Φ : ℝ → ℝ → E := fun s r => G r + s • Vc r + (1 - r / τ) • K₀ s + (r / τ) • K₁ s
      with hΦdef
    set Uv : ℝ → ℝ → E := fun s r => T r + s • V' r + (1 / τ) • (K₁ s - K₀ s) with hUvdef
    have hHV : ∀ s r, headVar S σ ℓ u₀ w V τ s r = c.symm (Φ s r) := fun s r => rfl
    have cK₀ : ContinuousAt K₀ 0 := (hK0' 0 h0ρ).continuousAt
    have cK₁ : ContinuousAt K₁ 0 := (hK1' 0 h0ρ).continuousAt
    have cΦ : ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) ((0 : ℝ), t) := by
      have cGt : ContinuousAt G t := (hG t htI).continuousAt
      have cVt : ContinuousAt Vc t := (hVd t htI).continuousAt
      have h1 : ContinuousAt (fun p : ℝ × ℝ => G p.2) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := G) (f := fun p : ℝ × ℝ => p.2) cGt continuousAt_snd
      have h2 : ContinuousAt (fun p : ℝ × ℝ => Vc p.2) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := Vc) (f := fun p : ℝ × ℝ => p.2) cVt continuousAt_snd
      have h3 : ContinuousAt (fun p : ℝ × ℝ => K₀ p.1) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := K₀) (f := fun p : ℝ × ℝ => p.1) cK₀ continuousAt_fst
      have h4 : ContinuousAt (fun p : ℝ × ℝ => K₁ p.1) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := K₁) (f := fun p : ℝ × ℝ => p.1) cK₁ continuousAt_fst
      exact ((h1.add (continuousAt_fst.smul h2)).add
        ((continuousAt_const.sub (continuousAt_snd.div_const τ)).smul h3)).add
        ((continuousAt_snd.div_const τ).smul h4)
    have hΦ0 : ∀ r, Φ 0 r = G r := fun r => by
      simp only [hΦdef, hK00, hK1z, zero_smul, smul_zero, add_zero]
    have hT0 : Φ 0 t ∈ c.target := by rw [hΦ0]; exact c.map_source (hIA t htI).2
    have hevΦ : ∀ᶠ p in 𝓝 ((0 : ℝ), t), Φ p.1 p.2 ∈ c.target :=
      cΦ.preimage_mem_nhds (c.open_target.mem_nhds hT0)
    have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 t, Φ s r ∈ c.target := by
      have h := hevΦ
      rw [nhds_prod_eq] at h
      exact h.curry
    have hsrcF : ∀ᶠ p in 𝓝 ((0 : ℝ), t), headVar S σ ℓ u₀ w V τ p.1 p.2 ∈ c.source :=
      hevΦ.mono fun p hp => by rw [hHV]; exact c.map_target hp
    have hdΦ : ∀ s, HasDerivAt (Φ s) (Uv s t) t := fun s =>
      SG35Chart.hasDerivAt_phi_t (hG t htI) (hVd t htI)
    have hdF : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ
        (fun r => c (headVar S σ ℓ u₀ w V τ s r)) t ∧
        famVelRead c (fun s r => headVar S σ ℓ u₀ w V τ s r) (s, t) = Uv s t ∧
        c (headVar S σ ℓ u₀ w V τ s t) = Φ s t := by
      filter_upwards [hev2] with s hs
      have heq : (fun r => c (headVar S σ ℓ u₀ w V τ s r)) =ᶠ[𝓝 t] Φ s :=
        hs.mono fun r hr => by simp only [hHV]; exact c.right_inv hr
      exact ⟨((hdΦ s).congr_of_eventuallyEq heq).differentiableAt,
        ((hdΦ s).congr_of_eventuallyEq heq).deriv, heq.self_of_nhds⟩
    have hE := famDensity_chart_ev S hc hsrcF (hdF.mono fun s hs => hs.1)
    have hE' : ∀ᶠ s in 𝓝 (0 : ℝ), famDensity S (fun s r => headVar S σ ℓ u₀ w V τ s r) s t =
        M.g (Φ s t) (Uv s t) (Uv s t) := by
      filter_upwards [hE, hdF] with s h1 h2
      rw [h1, h2.2.1, h2.2.2]
    have hxU : ∀ᶠ s in 𝓝 (0 : ℝ), Φ s t ∈ M.U := by
      filter_upwards [hev2] with s hs
      rw [S.domain c hc]; exact hs.self_of_nhds
    have hp : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => Φ s t)
        (Vc t + (1 - t / τ) • K₀' s + (t / τ) • K₁' s) s := by
      filter_upwards [hρnb] with s hs
      have h := ((((hasDerivAt_id s).smul_const (Vc t)).const_add (G t)).add
        ((hK0' s hs).const_smul (1 - t / τ))).add ((hK1' s hs).const_smul (t / τ))
      exact h.congr_deriv (by simp)
    have hu : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => Uv s t)
        (V' t + (1 / τ) • (K₁' s - K₀' s)) s := by
      filter_upwards [hρnb] with s hs
      have h := (((hasDerivAt_id s).smul_const (V' t)).const_add (T t)).add
        (((hK1' s hs).sub (hK0' s hs)).const_smul (1 / τ))
      exact h.congr_deriv (by simp)
    have hp1 : HasDerivAt (fun s => Vc t + (1 - t / τ) • K₀' s + (t / τ) • K₁' s) (κ t) 0 := by
      have h := (((hK0'' 0 h0ρ).const_smul (1 - t / τ)).const_add (Vc t)).add
        ((hK1'' 0 h0ρ).const_smul (t / τ))
      exact h.congr_deriv (by simp [hκdef, hk0def, hk1def])
    have hu1 : HasDerivAt (fun s => V' t + (1 / τ) • (K₁' s - K₀' s)) κ' 0 := by
      have h := (((hK1'' 0 h0ρ).sub (hK0'' 0 h0ρ)).const_smul (1 / τ)).const_add (V' t)
      exact h.congr_deriv (by simp [hκ'def, hk0def, hk1def])
    obtain ⟨D₁, hD1, hD10, hD11⟩ := chart_coeffs M hxU hp hu hp1 hu1
    have hcoef := coeffs_of_expr hD1 hD10 hD11 hE'
    -- values at `s = 0`
    have v1 : Φ 0 t = G t := hΦ0 t
    have hK01' : K₀' 0 = 0 := hK01
    have v2 : Vc t + (1 - t / τ) • K₀' 0 + (t / τ) • K₁' 0 = Vc t := by
      rw [hK01', hK1d0']; simp
    have v3 : Uv 0 t = T t := by simp [hUvdef, hK00, hK1z]
    have v4 : V' t + (1 / τ) • (K₁' 0 - K₀' 0) = V' t := by rw [hK01', hK1d0']; simp
    rw [v1, v2, v3, v4] at hcoef
    have hx := hGU t htI
    -- first coefficient
    have hfirst : fderiv ℝ M.g (G t) (Vc t) (T t) (T t) + 2 * M.g (G t) (V' t) (T t) =
        2 * S.gA γ (S.covDA γ V) (vel γ) t := by
      rw [S.gA_chart hc (hIA t htI).2, S.rep_covDA (hγ.curveDiffAt S (hIA t htI).1)
        (hV.alongDiffAt (hIA t htI).1) hc (hIA t htI).2, ← hTc t htI]
      simp only [LorentzMetricC2.covD]
      have c1 := M.compat hx (Vc t) (T t) (T t)
      rw [M.Γ_symm hx (Vc t) (T t)] at c1
      have s1 := M.symm hx (T t) (M.Γ (G t) (T t) (Vc t))
      show _ = 2 * M.g (G t) (deriv Vc t + M.Γ (G t) (deriv (fun s => c (γ s)) t) (Vc t))
        (deriv (fun s => c (γ s)) t)
      simp only [map_add, _root_.add_apply]
      linear_combination c1 + s1
    -- second coefficient
    have hsecond : chartQ M (G t) (Vc t) (κ t) (T t) (V' t) κ' =
        2 * (S.indexDensity γ V t + hd t) := by
      have alg := M.sg35_second_var_algebra hx (T t) (Vc t) (V' t) (κ t) κ'
      have hq : M.g (G t) (V' t + M.Γ (G t) (T t) (Vc t)) (V' t + M.Γ (G t) (T t) (Vc t)) -
          M.g (G t) (M.riem (G t) (Vc t) (T t) (T t)) (Vc t) = S.indexDensity γ V t := by
        simp only [LorentzSpacetimeC2.indexDensity]
        rw [S.gA_chart hc (hIA t htI).2, S.gA_chart hc (hIA t htI).2,
          S.rep_covDA (hγ.curveDiffAt S (hIA t htI).1) (hV.alongDiffAt (hIA t htI).1) hc
            (hIA t htI).2, S.riemA_chart hc (hIA t htI).2, ← hTc t htI]
        rfl
      rw [← hq]
      simp only [chartQ, hhddef, hAdef, hA'def, map_neg] at alg ⊢
      linear_combination 2 * alg
    rw [hfirst, hsecond] at hcoef
    exact hcoef











end General

end SG39Spec

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.SG39Spec.__p2m_sourceProof_645df7b9df85029f) := @SingularityLab.Geometry.SG39Spec.__p2m_sourceProof_645df7b9df85029f
