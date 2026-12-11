-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothArcChronIn.trans
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:26:03.859914+00:00
-- url     : https://prove2.me/submissions/836410ef-9161-40d7-8d65-3a99bc0c5a1d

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
import Definitions.hex_1d.hex_0a.Def_SingularityLab_C2Context_Geometry_C2HPCurveClassLocal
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
import Definitions.hex_1e.hex_8e.Def_SingularityLab_C2ProofContext_Geometry_C2HPCurveClassLocal
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_ec.hex_21.Def_SingularityLab_C2ProofContext_Geometry_C2PastRayAppend
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_ce.hex_ed.Def_SingularityLab_C2ProofContext_Geometry_C2SmoothArcBase
import Definitions.hex_30.hex_b4.Def_SingularityLab_C2ProofContext_Geometry_C2SmoothVelocityIntegral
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
import Theorems.hex_45.hex_bc.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2SmoothTLAt_comp_add
import Theorems.hex_be.hex_db.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2ConeT_segment
import Theorems.hex_5e.hex_84.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2SmoothTLPiece_chart
import Theorems.hex_8e.hex_ab.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isOpen_c2ChartT
import Theorems.hex_85.hex_11.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_piece_chart_cone
import Theorems.hex_81.hex_24.Thm_SingularityLab_Geometry_c2_exists_global_smooth_extension_on_cell
import Theorems.hex_04.hex_45.Thm_SingularityLab_Geometry_c2_exists_smooth_phase_corner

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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPCompactOpenCausalOn
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPCompactOpenCausalOn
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothArcChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothArcChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothTLAt
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothTLAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothTLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothTLPiece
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
open Set Filter Topology Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)





variable {S}



private theorem C2SmoothTLAt.congr {σ τ : ℝ → X} {t : ℝ}
    (hσ : S.C2SmoothTLAt σ t) (heq : τ =ᶠ[𝓝 t] σ) : S.C2SmoothTLAt τ t := by
  have hp : τ t = σ t := heq.self_of_nhds
  have hread : (fun r => chartAt E (τ t) (τ r)) =ᶠ[𝓝 t]
      (fun r => chartAt E (σ t) (σ r)) := by
    filter_upwards [heq] with r hr
    rw [hp,hr]
  refine ⟨hσ.1.congr_of_eventuallyEq heq,
    hσ.2.1.congr_of_eventuallyEq hread, ?_, ?_⟩
  · simpa only [gA,vel_congr (E := E) heq,hp] using hσ.2.2.1
  · simpa only [vel_congr (E := E) heq,hp] using hσ.2.2.2



private theorem c2_contDiffAt_smooth_chart_read {σ : ℝ → X} {t : ℝ}
    (hσ : S.C2SmoothTLAt σ t) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hs : σ t ∈ e.source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun r => e (σ r)) t := by
  have hτ := transition_contDiffAt (chart_mem_atlas E (σ t)) he
    (mem_transition_source (mem_chart_source E (σ t)) hs)
  exact (hτ.comp t hσ.2.1).congr_of_eventuallyEq
    (chart_curve_eventuallyEq hσ.1 (mem_chart_source E _))



end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



/-- Two actual constructed smooth arcs in the same open region concatenate to
ONE actual smooth strictly future timelike arc. The original physical join is
rounded, not retained as a stationary point. -/
private theorem C2SmoothArcChronIn.__p2m_sourceProof_1a6d0de70b6192d0 {G : Set X} {x y z : X}
    (hxy : S.C2SmoothArcChronIn G x y) (hyz : S.C2SmoothArcChronIn G y z)
    (hG : IsOpen G) : S.C2SmoothArcChronIn G x z := by
  classical
  obtain ⟨σ,a,b,A,B,hAa,hab,hbB,hσ,hσa,hσb,hσG⟩ := hxy
  obtain ⟨τ,c,d,C,D,hCc,hcd,hdD,hτ,hτc,hτd,hτG⟩ := hyz
  have hjoin : σ b = τ c := hσb.trans hτc.symm
  let e : OpenPartialHomeomorph X E := chartAt E (σ b)
  have he : e ∈ atlas E X := chart_mem_atlas E (σ b)
  have hse : σ b ∈ e.source := mem_chart_source E (σ b)
  have hte : τ c ∈ e.source := by rw [←hjoin]; exact hse
  let c₀ : ℝ → X := fun u => σ (u+b)
  let c₁ : ℝ → X := fun u => τ (u+c)
  have hp₀ : ∀ u : ℝ, u+b ∈ Icc A B → S.C2SmoothTLAt c₀ u := by
    intro u hu
    simpa only [c₀,add_sub_cancel_right] using C2SmoothTLAt.comp_add (hσ.2 (u+b) hu) b
  have hp₁ : ∀ u : ℝ, u+c ∈ Icc C D → S.C2SmoothTLAt c₁ u := by
    intro u hu
    simpa only [c₁,add_sub_cancel_right] using C2SmoothTLAt.comp_add (hτ.2 (u+c) hu) c
  have hzero₀ : S.C2SmoothTLAt c₀ 0 := hp₀ 0 (by simp only [zero_add]; exact ⟨(hAa.trans hab).le,hbB.le⟩)
  have hzero₁ : S.C2SmoothTLAt c₁ 0 := hp₁ 0 (by simp only [zero_add]; exact ⟨hCc.le,(hcd.trans hdD).le⟩)
  have hsrc₀ : c₀ 0 ∈ e.source := by simpa only [c₀,zero_add] using hse
  have hsrc₁ : c₁ 0 ∈ e.source := by simpa only [c₁,zero_add] using hte
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ),
      u+b ∈ Ioo A B ∧ u+c ∈ Ioo C D ∧ c₀ u ∈ e.source ∧ c₁ u ∈ e.source := by
    have h₀ : (fun u : ℝ => u+b) 0 ∈ Ioo A B := by
      simp only [zero_add]; exact ⟨hAa.trans hab,hbB⟩
    have h₁ : (fun u : ℝ => u+c) 0 ∈ Ioo C D := by
      simp only [zero_add]; exact ⟨hCc,hcd.trans hdD⟩
    filter_upwards [((continuousAt_id.add continuousAt_const).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds h₀)),
      ((continuousAt_id.add continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h₁)),
      hzero₀.1.preimage_mem_nhds (e.open_source.mem_nhds hsrc₀),
      hzero₁.1.preimage_mem_nhds (e.open_source.mem_nhds hsrc₁)] with u hu₀ hu₁ hs₀ hs₁
    exact ⟨hu₀,hu₁,hs₀,hs₁⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let q : ℝ := δ/4
  have hq : 0 < q := div_pos hδ (by norm_num)
  have hlocal : ∀ u ∈ Icc (-2*q) (2*q),
      u+b ∈ Ioo A B ∧ u+c ∈ Ioo C D ∧ c₀ u ∈ e.source ∧ c₁ u ∈ e.source := by
    intro u hu
    apply hball
    rw [Real.dist_eq,sub_zero,abs_lt]
    dsimp only [q] at hu
    constructor <;> linarith [hu.1,hu.2]
  have hinner : Icc (-q) q ⊆ Icc (-2*q) (2*q) := by
    intro u hu
    constructor <;> linarith [hu.1,hu.2]
  obtain ⟨F₀,hF₀,hF₀near⟩ := c2_exists_global_smooth_extension_on_cell
    (by linarith : -2*q < -q) (by linarith : -q < q) (by linarith : q < 2*q)
    (fun u hu => c2_contDiffAt_smooth_chart_read (hp₀ u ⟨(hlocal u hu).1.1.le,(hlocal u hu).1.2.le⟩)
      he (hlocal u hu).2.2.1)
  obtain ⟨F₁,hF₁,hF₁near⟩ := c2_exists_global_smooth_extension_on_cell
    (by linarith : -2*q < -q) (by linarith : -q < q) (by linarith : q < 2*q)
    (fun u hu => c2_contDiffAt_smooth_chart_read (hp₁ u ⟨(hlocal u hu).2.1.1.le,(hlocal u hu).2.1.2.le⟩)
      he (hlocal u hu).2.2.2)
  have hF₀eq : EqOn F₀ (fun u => e (c₀ u)) (Icc (-q) q) :=
    fun u hu => (hF₀near u hu).self_of_nhds
  have hF₁eq : EqOn F₁ (fun u => e (c₁ u)) (Icc (-q) q) :=
    fun u hu => (hF₁near u hu).self_of_nhds
  have h0q : (0 : ℝ) ∈ Icc (-q) q := by constructor <;> linarith
  have hFjoin : F₀ 0 = F₁ 0 := by
    rw [hF₀eq h0q,hF₁eq h0q]
    simpa only [c₀,c₁,zero_add] using congrArg e hjoin
  have hcone₀ : S.coneT e he (F₀ 0) (deriv F₀ 0) := by
    rw [hF₀eq h0q,(hF₀near 0 h0q).deriv_eq]
    exact piece_chart_coneT he hsrc₀ hzero₀.1 (hzero₀.2.1.of_le (by simp))
      hzero₀.2.2.1 hzero₀.2.2.2
  have hcone₁ : S.coneT e he (F₀ 0) (deriv F₁ 0) := by
    rw [hFjoin,hF₁eq h0q,(hF₁near 0 h0q).deriv_eq]
    exact piece_chart_coneT he hsrc₁ hzero₁.1 (hzero₁.2.1.of_le (by simp))
      hzero₁.2.2.1 hzero₁.2.2.2
  have htarget : F₀ 0 ∈ e.target := by rw [hF₀eq h0q]; exact e.map_source hsrc₀
  have hbaseG : e.symm (F₀ 0) ∈ G := by
    rw [hF₀eq h0q,e.left_inv hsrc₀]
    simpa only [c₀, zero_add] using hσG b ⟨(hAa.trans hab).le,hbB.le⟩
  let P : Set (E × E) := {p | p.1 ∈ e.target ∧ S.coneT e he p.1 p.2} ∩
    Prod.fst ⁻¹' (e.target ∩ e.symm ⁻¹' G)
  have hP : IsOpen P := (isOpen_c2ChartT he).inter
    ((e.isOpen_inter_preimage_symm hG).preimage continuous_fst)
  have hsegment : ∀ s ∈ Icc (0 : ℝ) 1,
      (F₀ 0,(1-s) • deriv F₀ 0+s • deriv F₁ 0) ∈ P := by
    intro s hs
    exact ⟨⟨htarget,c2ConeT_segment he htarget hcone₀ hcone₁ hs⟩,htarget,hbaseG⟩
  let ρ : ℝ := min q (min (b-a) (d-c))
  have hρ : 0 < ρ := lt_min hq (lt_min (sub_pos.mpr hab) (sub_pos.mpr hcd))
  obtain ⟨r,ξ,hr,hrρ,hξ,hξL,hξR,hξP⟩ :=
    c2_exists_smooth_phase_corner hF₀ hF₁ hFjoin hP hsegment hρ
  have hrq : r < q := hrρ.trans_le (min_le_left _ _)
  have hrba : r < b-a := hrρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrdc : r < d-c := hrρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let ζ : ℝ → X := fun u => e.symm (ξ u)
  have hζ : S.C2SmoothTLPiece ζ (-r) r :=
    c2SmoothTLPiece_chart he hξ (by linarith)
      (fun u hu => (hξP u hu).1.1) (fun u hu => (hξP u hu).1.2)
  let κ : ℝ → X := fun t => if t ≤ b-r then σ t else
    if t ≤ b+r then ζ (t-b) else τ (t-b+c)
  have hleft : EqOn κ σ (Iio (b-r/2)) := by
    intro t ht
    change t < b-r/2 at ht
    by_cases hcut : t ≤ b-r
    · simp only [κ,if_pos hcut]
    · have hcutR : t ≤ b+r := by linarith [ht]
      have huq : t-b ∈ Icc (-q) q := by constructor <;> linarith [ht,not_le.mp hcut]
      have hsrc : c₀ (t-b) ∈ e.source := (hlocal (t-b) (hinner huq)).2.2.1
      change (if t ≤ b-r then σ t else if t ≤ b+r then ζ (t-b) else τ (t-b+c))=σ t
      rw [if_neg hcut,if_pos hcutR]
      change e.symm (ξ (t-b))=σ t
      rw [hξL (by change t-b ≤ -r/2; linarith [ht]),hF₀eq huq,e.left_inv hsrc]
      simp only [c₀,sub_add_cancel]
  have hright : EqOn κ (fun t => τ (t-b+c)) (Ioi (b+r/2)) := by
    intro t ht
    change b+r/2 < t at ht
    have hcut : ¬t ≤ b-r := by linarith [ht]
    by_cases hcutR : t ≤ b+r
    · have huq : t-b ∈ Icc (-q) q := by constructor <;> linarith [ht,hcutR]
      have hsrc : c₁ (t-b) ∈ e.source := (hlocal (t-b) (hinner huq)).2.2.2
      change (if t ≤ b-r then σ t else if t ≤ b+r then ζ (t-b) else τ (t-b+c))=τ (t-b+c)
      rw [if_neg hcut,if_pos hcutR]
      change e.symm (ξ (t-b))=τ (t-b+c)
      rw [hξR (by change r/2 ≤ t-b; linarith [ht]),hF₁eq huq,e.left_inv hsrc]
    · simp only [κ,if_neg hcut,if_neg hcutR]
  have hmiddle : ∀ t ∈ Icc (b-r/2) (b+r/2),
      κ =ᶠ[𝓝 t] (fun s => ζ (s-b)) := by
    intro t ht
    have hl : b-r < t := by linarith [ht.1]
    have hr' : t < b+r := by linarith [ht.2]
    filter_upwards [Ioo_mem_nhds hl hr'] with s hs
    simp only [κ,if_neg (not_le.mpr hs.1),if_pos hs.2.le]
  have hκ : S.C2SmoothTLPiece κ A (b+D-c) := by
    refine ⟨by linarith,fun t ht => ?_⟩
    by_cases htL : t < b-r/2
    · have htσ : t ∈ Icc A B := ⟨ht.1,by linarith⟩
      exact C2SmoothTLAt.congr (hσ.2 t htσ)
        (hleft.eventuallyEq_of_mem (isOpen_Iio.mem_nhds htL))
    · by_cases htR : b+r/2 < t
      · have hw : t-b+c ∈ Icc C D := by constructor <;> linarith [ht.2]
        have hp := C2SmoothTLAt.comp_add (hτ.2 (t-b+c) hw) (c-b)
        have hi : (t-b+c)-(c-b)=t := by ring
        rw [hi] at hp
        have hf : (fun u => τ (u+(c-b)))=(fun u => τ (u-b+c)) := by
          funext u
          congr 1
          ring
        rw [hf] at hp
        exact C2SmoothTLAt.congr hp (hright.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds htR))
      · have hm : t ∈ Icc (b-r/2) (b+r/2) := ⟨not_lt.mp htL,not_lt.mp htR⟩
        have hu : t-b ∈ Icc (-r) r := by constructor <;> linarith [hm.1,hm.2]
        have hp := C2SmoothTLAt.comp_add (hζ.2 (t-b) hu) (-b)
        have hi : (t-b)-(-b)=t := by ring
        rw [hi] at hp
        have hf : (fun u => ζ (u+(-b)))=(fun u => ζ (u-b)) := by
          funext u
          rfl
        rw [hf] at hp
        exact C2SmoothTLAt.congr hp (hmiddle t hm)
  refine ⟨κ,a,b+d-c,A,b+D-c,hAa,by linarith,by linarith,hκ,?_,?_,?_⟩
  · have ht : a < b-r/2 := by linarith
    rw [hleft ht]
    exact hσa
  · have ht : b+r/2 < b+d-c := by linarith
    rw [hright ht]
    have hi : b+d-c-b+c=d := by ring
    change τ (b+d-c-b+c) = z
    rw [hi]
    exact hτd
  · intro t ht
    by_cases htL : t < b-r/2
    · rw [hleft htL]
      exact hσG t ⟨ht.1,by linarith⟩
    · by_cases htR : b+r/2 < t
      · rw [hright htR]
        exact hτG (t-b+c) ⟨by linarith,by linarith [ht.2]⟩
      · have hm : t ∈ Icc (b-r/2) (b+r/2) := ⟨not_lt.mp htL,not_lt.mp htR⟩
        rw [(hmiddle t hm).self_of_nhds]
        exact (hξP (t-b) ⟨by linarith [hm.1],by linarith [hm.2]⟩).2.2

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothArcChronIn.__p2m_sourceProof_1a6d0de70b6192d0) := @SingularityLab.Geometry.LorentzSpacetimeC2.C2SmoothArcChronIn.__p2m_sourceProof_1a6d0de70b6192d0
