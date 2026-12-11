-- Prove2me | solution 1 for SingularityLab.Geometry.c2_spacelike_two_point_log
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:28:59.256948+00:00
-- url     : https://prove2.me/submissions/64a30d84-22f4-41c4-b0f5-7f9388d5f968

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
import Definitions.hex_7c.hex_3c.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_55.hex_8f.Def_SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal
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
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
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
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_00.hex_65.Def_SingularityLab_C2ProofContext_Geometry_C2TrappedFocalEvent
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
import Definitions.hex_c7.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_30.hex_3b.Thm_SingularityLab_Geometry_exists_coercive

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
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart
end SingularityLab.Geometry.C2EmbeddedCarrierChart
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
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
end SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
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
namespace SingularityLab.Geometry.LorentzSpacetime.ChartVarAt
end SingularityLab.Geometry.LorentzSpacetime.ChartVarAt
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
namespace SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch
end SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch
namespace SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
end SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
namespace SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData
end SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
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
namespace SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.mk
end SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Two-point C¹ log with actual diagonal derivative preserves strict spacelikeness locally. -/
private theorem __p2m_sourceProof_0ed60fe66a0c24a0 {x₀ : E} {R₀ : ℝ} (hR : 0 < R₀)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ContinuousAt g x₀) {Φ : E → E → E}
    (hlogc : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (x₀, x₀))
    (hlogd : HasFDerivAt (fun q : E × E => Φ q.1 q.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x₀, x₀))
    (hself : ∀ x ∈ Metric.ball x₀ R₀, Φ x x = 0)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {φ : F' → E} {V : Set F'} {y₀ : F'} (hV : IsOpen V)
    (hφ : ContDiffAt ℝ 1 φ y₀) (hy₀ : y₀ ∈ V) (hφ0 : φ y₀ = x₀)
    (hsp : ∀ u, u ≠ 0 → 0 < g x₀ (fderiv ℝ φ y₀ u) (fderiv ℝ φ y₀ u)) :
    ∃ r > 0, Metric.ball y₀ r ⊆ V ∧
      (∀ y ∈ Metric.ball y₀ r, φ y ∈ Metric.ball x₀ R₀) ∧
      ∀ y₁ ∈ Metric.ball y₀ r, ∀ y₂ ∈ Metric.ball y₀ r, y₁ ≠ y₂ →
        0 < g (φ y₁) (Φ (φ y₁) (φ y₂)) (Φ (φ y₁) (φ y₂)) := by
  classical
  have hx₀ : x₀ ∈ Metric.ball x₀ R₀ := Metric.mem_ball_self hR
  have hφa : ContDiffAt ℝ 1 φ y₀ := hφ
  set Dφ := fderiv ℝ φ y₀
  set g₀ := g x₀
  -- coercivity of the induced metric
  obtain ⟨c₀, hc₀, hcoer⟩ := exists_coercive (q := fun u => g₀ (Dφ u) (Dφ u))
    ((g₀.continuous₂.comp ((Dφ.continuous).prodMk Dφ.continuous))) hsp
    (fun c u => by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
  -- strict differentiability of `H(y₁,y₂) = Φ(φ y₁, φ y₂)`
  set H : F' × F' → E := fun q => Φ (φ q.1) (φ q.2)
  have hpair : HasFDerivAt (fun q : F' × F' => (φ q.1, φ q.2))
      ((Dφ.comp (ContinuousLinearMap.fst ℝ F' F')).prod (Dφ.comp (ContinuousLinearMap.snd ℝ F' F')))
      (y₀, y₀) := by
    have h1 := (hφa.differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp (y₀, y₀) hasFDerivAt_fst).prodMk (h1.comp (y₀, y₀) hasFDerivAt_snd)
  have hΦd : HasFDerivAt (fun q : E × E => Φ q.1 q.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (φ y₀, φ y₀) := by
    rw [hφ0]; exact hlogd
  set DH := (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).comp
    ((Dφ.comp (ContinuousLinearMap.fst ℝ F' F')).prod (Dφ.comp (ContinuousLinearMap.snd ℝ F' F')))
  have hHd : HasFDerivAt H DH (y₀, y₀) :=
    HasFDerivAt.comp (g := fun q : E × E => Φ q.1 q.2) (f := fun q : F' × F' => (φ q.1, φ q.2))
      (y₀, y₀) hΦd hpair
  have hHc : ContDiffAt ℝ 1 H (y₀, y₀) := by
    have hΦc : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (φ y₀, φ y₀) := by
      rw [hφ0]; exact hlogc
    exact hΦc.comp (y₀, y₀) (((hφa.of_le (by simp)).comp _ contDiffAt_fst).prodMk
      ((hφa.of_le (by simp)).comp _ contDiffAt_snd))
  have hstrict := hHc.hasStrictFDerivAt' hHd one_ne_zero
  have hlo := hasStrictFDerivAt_iff_isLittleO.1 hstrict
  -- the constants
  set Cφ := ‖Dφ‖
  set Cg := ‖g₀‖
  set ε : ℝ := min 1 (c₀ / (4 * (Cg * (2 * Cφ + 1) + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : Cg * (2 * Cφ + 1) * ε ≤ c₀ / 4 := by
    have h := min_le_right 1 (c₀ / (4 * (Cg * (2 * Cφ + 1) + 1)))
    have hpos : 0 < 4 * (Cg * (2 * Cφ + 1) + 1) := by positivity
    rw [le_div_iff₀ hpos] at h
    nlinarith [norm_nonneg g₀, norm_nonneg Dφ]
  set η : ℝ := c₀ / (4 * (Cφ + 1) ^ 2)
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁p⟩ := Metric.eventually_nhds_iff.1 (hlo.def hε)
  have hgc : ContinuousAt (fun y => g (φ y)) y₀ :=
    ContinuousAt.comp (g := g) (f := φ) (x := y₀) (by rw [hφ0]; exact
      hg) hφa.continuousAt
  obtain ⟨δ₂, hδ₂, hδ₂p⟩ := Metric.continuousAt_iff.1 hgc η hη
  obtain ⟨δ₃, hδ₃, hδ₃p⟩ := Metric.isOpen_iff.1 hV y₀ hy₀
  obtain ⟨δ₄, hδ₄, hδ₄p⟩ := Metric.continuousAt_iff.1 hφa.continuousAt R₀ hR
  set r := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ y ∈ Metric.ball y₀ r, φ y ∈ Metric.ball x₀ R₀ := fun y hy => by
    have := hδ₄p (lt_of_lt_of_le hy hr4); rwa [hφ0] at this
  refine ⟨r, hr, fun y hy => hδ₃p (Metric.ball_subset_ball hr3 hy), hball, fun y₁ hy₁ y₂ hy₂ hne => ?_⟩
  -- the first-order expansion
  have hp : dist ((y₁, y₂), (y₁, y₁)) ((y₀, y₀), (y₀, y₀)) < δ₁ := by
    have h1 : dist y₁ y₀ < δ₁ := lt_of_lt_of_le hy₁ hr1
    have h2 : dist y₂ y₀ < δ₁ := lt_of_lt_of_le hy₂ hr1
    simp only [Prod.dist_eq]
    exact max_lt (max_lt h1 h2) (max_lt h1 h1)
  have hest := hδ₁p hp
  have hH0 : H (y₁, y₁) = 0 := hself _ (hball y₁ hy₁)
  set a := y₂ - y₁
  have ha : a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hDH : DH ((y₁, y₂) - (y₁, y₁)) = Dφ a := by simp [DH, a]
  have hna : ‖((y₁, y₂) - (y₁, y₁) : F' × F')‖ = ‖a‖ := by simp [a, Prod.norm_def]
  simp only [hH0, sub_zero, hDH, hna] at hest
  set Hv := Φ (φ y₁) (φ y₂)
  set A := Dφ a
  set R := Hv - A
  have hR : ‖R‖ ≤ ε * ‖a‖ := hest
  have hA : ‖A‖ ≤ Cφ * ‖a‖ := Dφ.le_opNorm a
  have hHv : Hv = A + R := by simp [R]
  have hnH : ‖Hv‖ ≤ (Cφ + 1) * ‖a‖ := by
    rw [hHv]; calc ‖A + R‖ ≤ ‖A‖ + ‖R‖ := norm_add_le _ _
      _ ≤ Cφ * ‖a‖ + ε * ‖a‖ := add_le_add hA hR
      _ ≤ (Cφ + 1) * ‖a‖ := by nlinarith [norm_nonneg a]
  have hg₀ : g₀ Hv Hv ≥ c₀ * ‖a‖ ^ 2 - Cg * (2 * Cφ + 1) * ε * ‖a‖ ^ 2 := by
    rw [hHv]
    have e : g₀ (A + R) (A + R) = g₀ A A + g₀ A R + g₀ R A + g₀ R R := by
      simp only [map_add, _root_.add_apply]; ring
    have b1 : |g₀ A R| ≤ Cg * ‖A‖ * ‖R‖ := by
      have := g₀.le_opNorm₂ A R; rwa [Real.norm_eq_abs] at this
    have b2 : |g₀ R A| ≤ Cg * ‖R‖ * ‖A‖ := by
      have := g₀.le_opNorm₂ R A; rwa [Real.norm_eq_abs] at this
    have b3 : |g₀ R R| ≤ Cg * ‖R‖ * ‖R‖ := by
      have := g₀.le_opNorm₂ R R; rwa [Real.norm_eq_abs] at this
    have hAA := hcoer a
    have hCg : 0 ≤ Cg := norm_nonneg _
    have hRa : Cg * ‖A‖ * ‖R‖ ≤ Cg * Cφ * ε * ‖a‖ ^ 2 := by
      have h1 := mul_le_mul hA hR (norm_nonneg _) (by positivity)
      have h2 : Cg * (‖A‖ * ‖R‖) ≤ Cg * (Cφ * ‖a‖ * (ε * ‖a‖)) := mul_le_mul_of_nonneg_left h1 hCg
      calc Cg * ‖A‖ * ‖R‖ = Cg * (‖A‖ * ‖R‖) := by ring
        _ ≤ Cg * (Cφ * ‖a‖ * (ε * ‖a‖)) := h2
        _ = Cg * Cφ * ε * ‖a‖ ^ 2 := by ring
    have hRR : Cg * ‖R‖ * ‖R‖ ≤ Cg * ε * ‖a‖ ^ 2 := by
      have h1 : ‖R‖ * ‖R‖ ≤ ε * ‖a‖ * (ε * ‖a‖) := mul_le_mul hR hR (norm_nonneg _) (by positivity)
      have h2 : ε * ‖a‖ * (ε * ‖a‖) ≤ ε * ‖a‖ ^ 2 := by
        have : ε * ‖a‖ * (ε * ‖a‖) = ε * (ε * ‖a‖ ^ 2) := by ring
        rw [this]
        have h3 : ε * ‖a‖ ^ 2 ≤ 1 * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)
        have h4 : ε * (ε * ‖a‖ ^ 2) ≤ ε * (1 * ‖a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hε.le
        linarith [show ε * (1 * ‖a‖ ^ 2) = ε * ‖a‖ ^ 2 by ring]
      have h5 : Cg * (‖R‖ * ‖R‖) ≤ Cg * (ε * ‖a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hCg
      calc Cg * ‖R‖ * ‖R‖ = Cg * (‖R‖ * ‖R‖) := by ring
        _ ≤ Cg * (ε * ‖a‖ ^ 2) := h5
        _ = Cg * ε * ‖a‖ ^ 2 := by ring
    have hRa' : Cg * ‖R‖ * ‖A‖ ≤ Cg * Cφ * ε * ‖a‖ ^ 2 := by
      have : Cg * ‖R‖ * ‖A‖ = Cg * ‖A‖ * ‖R‖ := by ring
      rw [this]; exact hRa
    have n1 := neg_abs_le (g₀ A R)
    have n2 := neg_abs_le (g₀ R A)
    have n3 := neg_abs_le (g₀ R R)
    rw [e]
    have : Cg * (2 * Cφ + 1) * ε * ‖a‖ ^ 2 =
        2 * (Cg * Cφ * ε * ‖a‖ ^ 2) + Cg * ε * ‖a‖ ^ 2 := by ring
    rw [this]
    linarith
  have hdist : dist (g (φ y₁)) (g (φ y₀)) < η := hδ₂p (lt_of_lt_of_le hy₁ hr2)
  rw [hφ0] at hdist
  have hdiff : |g (φ y₁) Hv Hv - g₀ Hv Hv| ≤ η * ‖Hv‖ * ‖Hv‖ := by
    have h1 := (g (φ y₁) - g₀).le_opNorm₂ Hv Hv
    rw [Real.norm_eq_abs] at h1
    simp only [_root_.sub_apply] at h1
    refine h1.trans ?_
    have : ‖g (φ y₁) - g₀‖ ≤ η := by rw [← dist_eq_norm]; exact hdist.le
    gcongr
  have hHH : η * ‖Hv‖ * ‖Hv‖ ≤ c₀ / 4 * ‖a‖ ^ 2 := by
    have h1 : ‖Hv‖ * ‖Hv‖ ≤ (Cφ + 1) ^ 2 * ‖a‖ ^ 2 := by
      have := mul_le_mul hnH hnH (norm_nonneg _) (by positivity); nlinarith
    have hC1 : 0 < Cφ + 1 := by positivity
    have h2 : η * (Cφ + 1) ^ 2 = c₀ / 4 := by
      simp only [η]; field_simp
    have h3 : η * (‖Hv‖ * ‖Hv‖) ≤ η * ((Cφ + 1) ^ 2 * ‖a‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hη.le
    calc η * ‖Hv‖ * ‖Hv‖ = η * (‖Hv‖ * ‖Hv‖) := by ring
      _ ≤ η * ((Cφ + 1) ^ 2 * ‖a‖ ^ 2) := h3
      _ = c₀ / 4 * ‖a‖ ^ 2 := by rw [← h2]; ring
  have hapos : 0 < ‖a‖ ^ 2 := by have := norm_pos_iff.2 ha; positivity
  have hεa : Cg * (2 * Cφ + 1) * ε * ‖a‖ ^ 2 ≤ c₀ / 4 * ‖a‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hεc (sq_nonneg _)
  have n1 := neg_abs_le (g (φ y₁) Hv Hv - g₀ Hv Hv)
  have hc4 : 0 < c₀ / 4 * ‖a‖ ^ 2 := by positivity
  linarith

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_0ed60fe66a0c24a0) := @SingularityLab.Geometry.__p2m_sourceProof_0ed60fe66a0c24a0
