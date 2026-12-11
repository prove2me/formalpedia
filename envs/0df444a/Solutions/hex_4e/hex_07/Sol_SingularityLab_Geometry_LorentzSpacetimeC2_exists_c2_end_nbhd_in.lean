-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.exists_c2_end_nbhd_in
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:16:57.735837+00:00
-- url     : https://prove2.me/submissions/eb9866ce-1809-4612-896b-dbcdb2147e68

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
import Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec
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
import Definitions.hex_6f.hex_83.Def_SingularityLab_C2ProofContext_Geometry_C2BoundaryLocalNull
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_57.hex_0d.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCoreHelpers
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_c9.hex_82.Def_SingularityLab_C2ProofContext_Geometry_C2CausalHorizonBase
import Definitions.hex_4a.hex_1b.Def_SingularityLab_C2ProofContext_Geometry_C2CausalLengthBase
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_7a.hex_9f.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.hex_d0.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_ec.hex_21.Def_SingularityLab_C2ProofContext_Geometry_C2PastRayAppend
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_f6.hex_42.Def_SingularityLab_C2ProofContext_Geometry_C2TimeReverse
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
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
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_5c.hex_a2.Def_SingularityLab_C2ProofContext_Geometry_SG36Spec
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec
import Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
import Definitions.hex_01.hex_4d.Def_SingularityLab_C2ProofContext_Geometry_SG40Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_c9.hex_01.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_CCPiece_tendsto_properTimeC2_left
import Theorems.hex_a2.hex_4e.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2TLPiece_chartLine_actual
import Theorems.hex_8e.hex_ab.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isOpen_c2ChartT
import Theorems.hex_85.hex_11.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_piece_chart_cone
import Theorems.hex_f6.hex_99.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_pwc2_restrict
import Theorems.hex_c5.hex_c0.Thm_SingularityLab_Geometry_PWC2_exists_piece_c2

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
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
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
namespace SingularityLab.Geometry.SG40Spec
end SingularityLab.Geometry.SG40Spec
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2AllCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2AllCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
end SingularityLab.Geometry.LorentzSpacetimeC2.C2ConeAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetimeC2.C2IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastCausalRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
end SingularityLab.Geometry.LorentzSpacetimeC2.C2PastTimelikeRay
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk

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







































private theorem differentiableAt_chart {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    DifferentiableAt ℝ (fun s => e (γ s)) t :=
  (hasDerivAt_chart hγ he ht).differentiableAt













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

/-- Transport a finite piecewise curve along an endpoint-preserving equality on its whole
parameter interval.  The `hQlt` hypothesis lets the inductive trans case restrict the equality to
each subinterval. -/
private theorem congr
    {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop} {c c' : ℝ → Y} {a b : ℝ}
    (hQlt : ∀ {σ s t}, Q σ s t → s < t)
    (h : PWC2 Q c a b) (heq : EqOn c c' (Icc a b)) : PWC2 Q c' a b := by
  induction h with
  | piece σ hσ hσeq =>
      exact PWC2.piece σ hσ (fun t ht => (heq ht).symm.trans (hσeq ht))
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
      have hab : a ≤ b := (h₁.lt (fun _ _ _ hσ => hQlt hσ)).le
      have hbd : b ≤ d := (h₂.lt (fun _ _ _ hσ => hQlt hσ)).le
      exact PWC2.trans
        (ih₁ (fun t ht => heq ⟨ht.1, ht.2.trans hbd⟩))
        (ih₂ (fun t ht => heq ⟨hab.trans ht.1, ht.2⟩))



end PWC2

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}















/-- Restrict a finite piecewise actual C² timelike curve to a strictly shorter closed segment. -/
private theorem IsPWFutureTimelikeC2.restrict {c : ℝ → X} {a b s t : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    S.IsPWFutureTimelikeC2 c s t := by
  unfold IsPWFutureTimelikeC2 at h ⊢
  exact pwc2_restrict (fun _ _ _ u v hσ huv hvt hwb =>
    ⟨hvt, fun r hr => hσ.2 r ⟨huv.trans hr.1, hr.2.trans hwb⟩⟩)
    h has hst htb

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

private theorem pw_timelike_causal {c : ℝ → X} {a b : ℝ} (h : S.IsPWFutureTimelikeC2 c a b) :
    S.IsPWFutureCausalC2 c a b :=
  PWC2.mono (fun _ _ _ hσ => TLPiece.cc hσ) h







private theorem piece_chart_coneT {σ : ℝ → X} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : σ t ∈ e.source) (hc : ContinuousAt σ t)
    (h1 : ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t)
    (hgA : S.gA σ (vel σ) (vel σ) t < 0) (hF : S.IsFutureVecC2 (σ t) (vel σ t)) :
    S.coneT e he (e (σ t)) (deriv (fun s => e (σ s)) t) := by
  have hv0 : vel (E := E) σ t ≠ 0 := fun h0 => by simp [gA, h0] at hgA
  obtain ⟨-, hfut, hg⟩ := piece_chart_cone he ht hc h1 hv0 hgA.le hF
  exact ⟨by rw [← hg]; exact hgA, hfut⟩



variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E} {ρ κ r : ℝ}
  {Φ : E → E → E}







end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral SG40Spec

namespace PWC2
variable {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop}



/-- Actual shared-parameter concatenation: no derivative at the join is needed. -/
private theorem glue_c2 {c₁ c₂ : ℝ → Y} {a b d : ℝ}
    (hQ : ∀ σ a b, Q σ a b → a < b)
    (h₁ : PWC2 Q c₁ a b) (h₂ : PWC2 Q c₂ b d) (hb : c₁ b = c₂ b) :
    PWC2 Q (fun t => if t ≤ b then c₁ t else c₂ t) a d := by
  apply PWC2.trans
  · exact PWC2.congr (fun {_ _ _} h => hQ _ _ _ h) h₁
      (fun t ht => by simp [ht.2])
  · apply PWC2.congr (fun {_ _ _} h => hQ _ _ _ h) h₂
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp [hb]
    · simp [not_le.2 h]
end PWC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



private theorem IsPWFutureTimelikeC2.glue_c2 {c₁ c₂ : ℝ → X} {a b d : ℝ}
    (h₁ : S.IsPWFutureTimelikeC2 c₁ a b) (h₂ : S.IsPWFutureTimelikeC2 c₂ b d)
    (hb : c₁ b = c₂ b) :
    S.IsPWFutureTimelikeC2 (fun t => if t ≤ b then c₁ t else c₂ t) a d :=
  PWC2.glue_c2 (fun _ _ _ h => h.1) h₁ h₂ hb

/-- The sqrt integrand is nonnegative even when integrability is not given. -/
private theorem properTimeC2_nonneg_of_le (S : LorentzSpacetimeC2 E X) (c : ℝ → X)
    {a b : ℝ} (hab : a ≤ b) : 0 ≤ S.properTimeC2 c a b := by
  unfold properTimeC2
  exact intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)









end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open ContinuousLinearMap Set Filter Topology MeasureTheory intervalIntegral SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

private theorem c2TLPiece_shifted_chartLine {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {a b : ℝ} (hab : a < b) {y₀ u : E}
    (hmem : ∀ t ∈ Icc a b, y₀ + (t - a) • u ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (y₀ + (t - a) • u) u) :
    S.TLPiece (fun t => e.symm (y₀ + (t - a) • u)) a b := by
  have heq : ∀ t : ℝ, y₀ + (t - a) • u = (y₀ - a • u) + t • u := by
    intro t
    rw [sub_smul]
    abel
  simpa only [heq] using c2TLPiece_chartLine_actual he hab
    (fun t ht => by rw [← heq]; exact hmem t ht)
    (fun t ht => by rw [← heq]; exact hcone t ht)

private theorem __p2m_sourceProof_50233cc31aee7307 {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureTimelikeC2 c a b) {η : ℝ}
    (hη : 0 < η) {W : Set X} (hW : W ∈ 𝓝 (c b)) :
    ∃ V ∈ 𝓝 (c b), ∀ y ∈ V, ∃ c' : ℝ → X, S.IsPWFutureTimelikeC2 c' a b ∧ c' a = c a ∧ c' b = y ∧
      S.properTimeC2 c a b - η < S.properTimeC2 c' a b ∧
      ∀ t ∈ Icc a b, c' t ∈ c '' Icc a b ∪ W := by
  have hab := hc.lt (fun _ _ _ h => h.1)
  obtain ⟨σ, b₀, b', hσ, heq, hbm, hsub⟩ := PWC2.exists_piece_c2 (fun _ _ _ h => h.1) hc b ⟨hab.le, le_rfl⟩
  have hb' : b' = b := le_antisymm (hsub ⟨hσ.1.le, le_rfl⟩).2 hbm.2
  subst hb'
  have hσb := hσ.2 b' ⟨hσ.1.le, le_rfl⟩
  have hσdiff : CurveDiffAt (E := E) σ b' :=
    ⟨hσb.1, hσb.2.1.differentiableAt (by norm_num)⟩
  set e := chartAt E (σ b')
  have he : e ∈ atlas E X := chart_mem_atlas E (σ b')
  have hxe : σ b' ∈ e.source := mem_chart_source E (σ b')
  set D := deriv (fun s => e (σ s)) b'
  have hD : HasDerivAt (fun s => e (σ s)) D b' :=
    (differentiableAt_chart hσdiff he hxe).hasDerivAt
  have hcone : S.coneT e he (e (σ b')) D :=
    piece_chart_coneT he hxe hσb.1 hσb.2.1 hσb.2.2.1 hσb.2.2.2
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.1 (isOpen_c2ChartT (S := S) he) (e (σ b'), D)
    ⟨e.map_source hxe, hcone⟩
  have hσbW : W ∈ 𝓝 (σ b') := by rw [← heq ⟨hσ.1.le, le_rfl⟩]; exact hW
  have hWsymm : e.symm ⁻¹' W ∈ 𝓝 (e (σ b')) := by
    have := (e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds
      (by rw [e.left_inv hxe]; exact hσbW)
    exact this
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hWsymm
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hball : ∀ {p : E × E}, p ∈ Metric.ball (e (σ b'), D) ρ →
      p ∈ {q : E × E | q.1 ∈ e.target ∧ S.coneT e he q.1 q.2} := fun hp =>
    hball₁ (Metric.ball_subset_ball (min_le_left ρ₁ ρ₂) hp)
  have hballW : Metric.ball (e (σ b')) ρ ⊆ e.symm ⁻¹' W :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
  -- choice of `t₁`
  have hcont : ContinuousAt (fun s => e (σ s)) b' := hD.continuousAt
  have h1 : ∀ᶠ t in 𝓝[<] b', max a b₀ < t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hab hσ.1)) fun t ht => ht.1
  have h2 : ∀ᶠ t in 𝓝[<] b', ∀ s ∈ Icc t b', σ s ∈ e.source ∧
      dist (e (σ s)) (e (σ b')) < ρ / 2 := by
    have hev : ∀ᶠ s in 𝓝 b', σ s ∈ e.source ∧ dist (e (σ s)) (e (σ b')) < ρ / 2 :=
      (eventually_mem_source hσb.1 hxe).and
        (hcont.eventually (Metric.ball_mem_nhds _ (half_pos hρ)))
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [Ioo_mem_nhdsLT (show b' - δ < b' by linarith)] with t ht s hs
    refine hδs ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1]
  have h3 : ∀ᶠ t in 𝓝[<] b', dist ((b' - t)⁻¹ • (e (σ b') - e (σ t))) D < ρ / 2 := by
    have hsl := hD.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b')
    filter_upwards [hsl.eventually (Metric.ball_mem_nhds _ (half_pos hρ)),
      self_mem_nhdsWithin] with t ht htb
    have : slope (fun s => e (σ s)) b' t = (b' - t)⁻¹ • (e (σ b') - e (σ t)) := by
      rw [slope_def_module]
      rw [show t - b' = -(b' - t) by ring, inv_neg, neg_smul, ← smul_neg, neg_sub]
    rw [← this]; exact ht
  have h4 : ∀ᶠ t in 𝓝[<] b', S.properTimeC2 σ t b' < η :=
    (hσ.cc.tendsto_properTimeC2_left).eventually (gt_mem_nhds hη)
  obtain ⟨t₁, ht₁a, ht₁s, ht₁d, ht₁L, ht₁b⟩ :=
    (h1.and (h2.and (h3.and (h4.and self_mem_nhdsWithin)))).exists
  have ht₁b : t₁ < b' := ht₁b
  have hat₁ : a < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁a
  have hb₀t₁ : b₀ < t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁a
  have hpos : 0 < b' - t₁ := by linarith
  set z := e (σ t₁)
  set r := min (ρ / 2) ((b' - t₁) * (ρ / 2))
  have hr : 0 < r := lt_min (half_pos hρ) (mul_pos hpos (half_pos hρ))
  refine ⟨e.source ∩ (fun x => e x) ⁻¹' Metric.ball (e (σ b')) r, ?_, ?_⟩
  · exact Filter.inter_mem (e.open_source.mem_nhds (heq ⟨hσ.1.le, le_rfl⟩ ▸ hxe))
      ((e.continuousAt (heq ⟨hσ.1.le, le_rfl⟩ ▸ hxe)).preimage_mem_nhds
        (by rw [heq ⟨hσ.1.le, le_rfl⟩]; exact Metric.ball_mem_nhds _ hr))
  rintro y ⟨hys, hyb⟩
  set u := (b' - t₁)⁻¹ • (e y - z)
  have hyb' : dist (e y) (e (σ b')) < r := hyb
  -- the chart segment
  have hpt : ∀ t ∈ Icc t₁ b', z + (t - t₁) • u ∈ Metric.ball (e (σ b')) (ρ / 2) := by
    intro t ht
    have hl : z + (t - t₁) • u = (1 - (t - t₁) / (b' - t₁)) • z + ((t - t₁) / (b' - t₁)) • e y := by
      simp only [u, smul_smul, smul_sub]
      rw [show (t - t₁) * (b' - t₁)⁻¹ = (t - t₁) / (b' - t₁) by ring, sub_smul, one_smul]
      abel
    rw [hl]
    have hl0 : 0 ≤ (t - t₁) / (b' - t₁) := div_nonneg (by linarith [ht.1]) hpos.le
    have hl1 : (t - t₁) / (b' - t₁) ≤ 1 := (div_le_one hpos).2 (by linarith [ht.2])
    refine (convex_ball (e (σ b')) (ρ / 2)) ?_ ?_ (by linarith) hl0 (by ring)
    · exact (ht₁s t₁ ⟨le_rfl, ht₁b.le⟩).2
    · exact lt_of_lt_of_le hyb' (min_le_left _ _)
  have hu : dist u D < ρ := by
    have e1 : u = (b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b')) := by
      simp only [u, ← smul_add]; congr 1; abel
    rw [e1]
    calc dist ((b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b'))) D
        ≤ dist ((b' - t₁)⁻¹ • (e (σ b') - z)) D + ‖(b' - t₁)⁻¹ • (e y - e (σ b'))‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖(b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b')) - D‖
              = ‖((b' - t₁)⁻¹ • (e (σ b') - z) - D) + (b' - t₁)⁻¹ • (e y - e (σ b'))‖ := by
                congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := by
          refine add_lt_add ht₁d ?_
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, ← dist_eq_norm]
          rw [inv_mul_lt_iff₀ hpos]
          calc dist (e y) (e (σ b')) < r := hyb'
            _ ≤ (b' - t₁) * (ρ / 2) := min_le_right _ _
      _ = ρ := by ring
  have hseg : ∀ t ∈ Icc t₁ b', z + (t - t₁) • u ∈ e.target ∧ S.coneT e he (z + (t - t₁) • u) u :=
    fun t ht => hball (show (z + (t - t₁) • u, u) ∈ Metric.ball (e (σ b'), D) ρ by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.1 (hpt t ht)).trans (half_lt_self hρ)) hu)
  have hℓ := c2TLPiece_shifted_chartLine he ht₁b (fun t ht => (hseg t ht).1) (fun t ht => (hseg t ht).2)
  have hℓ0 : e.symm (z + (t₁ - t₁) • u) = c t₁ := by
    rw [sub_self, zero_smul, add_zero, e.left_inv (ht₁s t₁ ⟨le_rfl, ht₁b.le⟩).1,
      heq ⟨hb₀t₁.le, ht₁b.le⟩]
  have hℓ1 : e.symm (z + (b' - t₁) • u) = y := by
    simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel, e.left_inv hys]
  have hc₁ : S.IsPWFutureTimelikeC2 c a t₁ := hc.restrict le_rfl hat₁ ht₁b.le
  have hglue := hc₁.glue_c2 (PWC2.piece _ hℓ (fun t _ => rfl) : S.IsPWFutureTimelikeC2 _ t₁ b') hℓ0.symm
  refine ⟨_, hglue, by simp [hat₁.le], by simp [not_le.2 ht₁b, hℓ1], ?_⟩
  -- proper time
  have hglueA : S.IsPWFutureTimelikeC2 (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u))
      a t₁ := hglue.restrict le_rfl hat₁ ht₁b.le
  have hglueB : S.IsPWFutureTimelikeC2 (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u))
      t₁ b' := hglue.restrict hat₁.le ht₁b le_rfl
  rw [S.pw_properTime_add (pw_timelike_causal hglueA) (pw_timelike_causal hglueB), S.pw_properTime_add (pw_timelike_causal hc₁) (pw_timelike_causal (hc.restrict hat₁.le ht₁b le_rfl))]
  have e1 : S.properTimeC2 (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u)) a t₁ =
      S.properTimeC2 c a t₁ := properTime_congr_piece hat₁.le fun t ht => by simp [ht.2]
  have e2 : S.properTimeC2 c t₁ b' = S.properTimeC2 σ t₁ b' :=
    properTime_congr_piece ht₁b.le fun t ht => heq ⟨hb₀t₁.le.trans ht.1, ht.2⟩
  rw [e1, e2]
  have hnonneg : 0 ≤ S.properTimeC2
      (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u)) t₁ b' :=
    S.properTimeC2_nonneg_of_le _ ht₁b.le
  refine ⟨by linarith, fun t ht => ?_⟩
  by_cases htt : t ≤ t₁
  · simp only [htt, if_true]; exact Or.inl ⟨t, ⟨ht.1, htt.trans ht₁b.le⟩, rfl⟩
  · simp only [htt, if_false]
    push Not at htt
    exact Or.inr (hballW (Metric.ball_subset_ball (half_le_self hρ.le) (hpt t ⟨htt.le, ht.2⟩)))







end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_50233cc31aee7307) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_50233cc31aee7307
