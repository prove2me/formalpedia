-- Prove2me | solution 1 for SingularityLab.Geometry.SG40Spec.correctedPieceCriterion
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:24:52.024518+00:00
-- url     : https://prove2.me/submissions/5da2300a-54ab-4ae2-a0d2-bd6303a17bab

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
import Definitions.hex_01.hex_4d.Def_SingularityLab_C2ProofContext_Geometry_SG40Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_90.hex_62.Thm_SingularityLab_Geometry_SG37Spec_chordTimelikeOfDensity
import Theorems.hex_ed.hex_5c.Thm_SingularityLab_Geometry_SG40Spec_c1CurveAt_of_chart
import Theorems.hex_3c.hex_82.Thm_SingularityLab_Geometry_SG40Spec_ftl_shift
import Theorems.hex_45.hex_7d.Thm_SingularityLab_Geometry_SG40Spec_unif_corr
import Theorems.hex_23.hex_24.Thm_SingularityLab_Geometry_SG40Spec_unif_taylor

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
namespace SingularityLab.Geometry.SG40Spec.GluedData
end SingularityLab.Geometry.SG40Spec.GluedData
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

namespace SG35Spec

open ContinuousLinearMap Filter Topology Set SG31Spec SG32Spec SG33Spec SG34Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- The energy density of a curve only depends on the curve near `t`. -/
private theorem gA_vel_congr (S : LorentzSpacetimeC2 E X) {F G : ℝ → X} {t : ℝ} (h : F =ᶠ[𝓝 t] G) :
    S.gA F (vel F) (vel F) t = S.gA G (vel G) (vel G) t := by
  have ht : F t = G t := h.eq_of_nhds
  have hv : vel (E := E) F t = vel G t := by
    simp only [vel]
    rw [ht]
    exact (h.fun_comp (chartAt E (G t))).deriv_eq
  simp only [LorentzSpacetimeC2.gA]
  rw [hv, ht]

variable {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}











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



























/-- **The geometric identity**: for a chart geodesic `G` (`T = G′`, `T′ = −Γ(T,T)`) the correction
terms combine into the derivative of `ν g(L, T)`. -/
private theorem correction_algebra (M : LorentzMetricC2 E) {x T L L' : E} (hx : x ∈ M.U) (ν ν' : ℝ) :
    fderiv ℝ M.g x ((2 : ℝ) • (ν • L)) T T + 2 * M.g x ((2 : ℝ) • (ν' • L + ν • L')) T =
      4 * (ν' * M.g x L T + ν * (fderiv ℝ M.g x T L T + M.g x L' T + M.g x L (-M.Γ x T T))) := by
  simp only [map_smul, map_add, map_neg, _root_.smul_apply,
    _root_.add_apply, smul_eq_mul]
  have c1 := M.compat hx L T T
  have c2 := M.compat hx T L T
  rw [M.Γ_symm hx T L] at c2
  have s1 := M.symm hx T (M.Γ x L T)
  linear_combination (2 * ν) * c1 - (4 * ν) * c2 + (2 * ν) * s1





























end General

end SG39Spec

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG39Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]





















private theorem box_Icc {O : Set (ℝ × ℝ)} (hO : IsOpen O) {a c : ℝ} (hK : ∀ r ∈ Icc a c, ((0 : ℝ), r) ∈ O) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ r ∈ Icc a c, (s, r) ∈ O := by
  have hc : IsCompact ({(0 : ℝ)} ×ˢ Icc a c) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hO (by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact hK y hy)
  refine ⟨δ, hδ, fun s hs r hr => hsub ?_⟩
  refine Metric.mem_cthickening_of_dist_le (s, r) (0, r) δ _ ⟨rfl, hr⟩ ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero]
  exact max_le (abs_le.2 hs) hδ.le























end SG40Spec

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG39Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



















private theorem c1_of_hasDerivAt_Ioo {f f' : ℝ → E} {t c d : ℝ} (ht : t ∈ Ioo c d)
    (hd : ∀ r ∈ Ioo c d, HasDerivAt f (f' r) r) (hc : ContinuousOn f' (Ioo c d)) :
    ContDiffAt ℝ 1 f t := by
  have hO : IsOpen (Ioo c d) := isOpen_Ioo
  have h : ContDiffOn ℝ 1 f (Ioo c d) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hO]
    refine ⟨fun r hr => (hd r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero.2 hc).congr fun r hr => (hd r hr).deriv
  exact h.contDiffAt (Ioo_mem_nhds ht.1 ht.2)



private theorem vel_shift (c : ℝ → X) (a r : ℝ) :
    vel (E := E) (fun r => c (a + r)) r = vel (E := E) c (a + r) :=
  deriv_comp_const_add (fun t => chartAt E (c (a + r)) (c t)) a r



private theorem c1_shift {c : ℝ → X} {a r : ℝ} (h : C1CurveAt (E := E) c (a + r)) :
    C1CurveAt (E := E) (fun r => c (a + r)) r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨ContinuousAt.comp (g := c) (f := fun r : ℝ => a + r) (x := r) h1
    (continuous_const.add continuous_id).continuousAt, ?_⟩
  exact ContDiffAt.comp (g := fun t => chartAt E (c (a + r)) (c t)) (f := fun r : ℝ => a + r) r h2
    (contDiffAt_const.add contDiffAt_id)



set_option maxHeartbeats 8000000 in
private theorem __p2m_sourceProof_655ed773e95dc4f0 (S : LorentzSpacetimeC2 E X) : CorrectedPieceCriterion S := by
  intro F γ I e he ν ν' L L' D₁ D₂ a b η l r hγ hlrI hla hab hbr hη hF0 hbox hxc huc hD₂c hνL
    hν'c hL'c hn hD0 hD10
  set M := S.metric e he with hMdef
  have hU : M.U = e.target := S.domain e he
  set x : ℝ × ℝ → E := famRead e F with hxdef
  set u : ℝ × ℝ → E := famVelRead e F with hudef
  set N : ℝ → E := fun t => ν t • L t with hNdef
  set N' : ℝ → E := fun t => ν' t • L t + ν t • L' t with hN'def
  have hBo : IsOpen (Ioo (-η) η ×ˢ Ioo l r) := isOpen_Ioo.prod isOpen_Ioo
  have hIab : ∀ t ∈ Icc a b, t ∈ Ioo l r := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0η : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have hbn : ∀ t ∈ Icc a b, Ioo (-η) η ×ˢ Ioo l r ∈ 𝓝 ((0 : ℝ), t) := fun t ht =>
    hBo.mem_nhds ⟨h0η, hIab t ht⟩
  have hxat : ∀ t ∈ Icc a b, ContinuousAt x (0, t) := fun t ht => hxc.continuousAt (hbn t ht)
  have huat : ∀ t ∈ Icc a b, ContinuousAt u (0, t) := fun t ht => huc.continuousAt (hbn t ht)
  have hNd : ∀ t ∈ Ioo l r, HasDerivAt N (N' t) t := fun t ht => by
    have h := (hνL t ht).1.smul (hνL t ht).2
    exact h.congr_deriv (by simp only [hN'def]; abel)
  have hνc : ContinuousOn ν (Ioo l r) := fun t ht => (hνL t ht).1.continuousAt.continuousWithinAt
  have hLc : ContinuousOn L (Ioo l r) := fun t ht => (hνL t ht).2.continuousAt.continuousWithinAt
  have hNc : ContinuousOn N (Ioo l r) := hνc.smul hLc
  have hN'c : ContinuousOn N' (Ioo l r) := (hν'c.smul hLc).add (hνc.smul hL'c)
  have hN'at : ∀ t ∈ Icc a b, ContinuousAt N' t := fun t ht =>
    hN'c.continuousAt (isOpen_Ioo.mem_nhds (hIab t ht))
  have hx0U : ∀ t ∈ Icc a b, x (0, t) ∈ M.U := fun t ht => by
    rw [hU]; exact e.map_source (hbox 0 h0η t (hIab t ht)).1
  -- the base reading is the chart geodesic
  have hγe : ∀ t ∈ Ioo l r, γ t ∈ e.source := fun t ht => by
    rw [← hF0 t ht]; exact (hbox 0 h0η t ht).1
  have hGgeo : M.IsGeodesic (fun t => e (γ t)) (Ioo l r) :=
    hγ.chart S he isOpen_Ioo isPreconnected_Ioo ⟨a, by linarith, by linarith⟩ hlrI hγe
  have hx0 : ∀ t ∈ Ioo l r, x (0, t) = e (γ t) := fun t ht => by
    show e (F 0 t) = e (γ t); rw [hF0 t ht]
  have hu0 : ∀ t ∈ Ioo l r, u (0, t) = deriv (fun r' => e (γ r')) t := fun t ht => by
    show deriv (fun r' => e (F 0 r')) t = deriv (fun r' => e (γ r')) t
    have hev : (fun r' => e (F 0 r')) =ᶠ[𝓝 t] fun r' => e (γ r') :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun r hr => by
        show e (F 0 r) = e (γ r); rw [hF0 r hr]
    exact hev.deriv_eq
  -- the algebra `C = −2ν′`
  have halg : ∀ t ∈ Icc a b, fderiv ℝ M.g (x (0, t)) (N t) (u (0, t)) (u (0, t)) +
      2 * M.g (x (0, t)) (u (0, t)) (N' t) = -2 * ν' t := by
    intro t ht
    have htI := hIab t ht
    rw [hx0 t htI, hu0 t htI]
    set G := fun r => e (γ r) with hGdef
    set T := deriv G with hTdef
    have hGU : G t ∈ M.U := hGgeo.mem_U t htI
    have hlamd : HasDerivAt (fun r => M.g (G r) (L r) (T r))
        (fderiv ℝ M.g (G t) (T t) (L t) (T t) + M.g (G t) (L' t) (T t) +
          M.g (G t) (L t) (-M.Γ (G t) (T t) (T t))) t := by
      have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (T t)) t :=
        ((M.contDiffAt_g hGU).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
          (hGgeo.hasDerivAt t htI)
      have h := (hg.clm_apply (hνL t htI).2).clm_apply (hGgeo.hasDerivAt_deriv t htI)
      exact h.congr_deriv (by simp only [add_apply]; abel)
    have hlam0 : fderiv ℝ M.g (G t) (T t) (L t) (T t) + M.g (G t) (L' t) (T t) +
        M.g (G t) (L t) (-M.Γ (G t) (T t) (T t)) = 0 := by
      have hw : HasDerivWithinAt (fun r => M.g (G r) (L r) (T r)) 0 (Icc a b) t :=
        (hasDerivWithinAt_const t (Icc a b) (-1 : ℝ)).congr (fun r hr => hn r hr) (hn t ht)
      exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hlamd.hasDerivWithinAt hw
    have hlamt : M.g (G t) (L t) (T t) = -1 := hn t ht
    have hc := correction_algebra M (T := T t) (L := L t) (L' := L' t) hGU (ν t) (ν' t)
    rw [hlam0, hlamt] at hc
    simp only [map_smul, map_add, _root_.smul_apply, _root_.add_apply, smul_eq_mul] at hc
    simp only [hNdef, hN'def, map_smul, map_add, _root_.smul_apply, smul_eq_mul]
    rw [M.symm hGU (T t) (L t), M.symm hGU (T t) (L' t)]
    linarith
  -- chart formulas
  have hdens : ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo l r,
      famDensity S F s t = M.g (x (s, t)) (u (s, t)) (u (s, t)) := by
    intro s hs t ht
    obtain ⟨hsrc, hd, -, -⟩ := hbox s hs t ht
    have hcont : ContinuousAt (F s) t := by
      have hc : ContinuousAt (fun r => e (F s r)) t := hd.continuousAt
      have hsy : ContinuousAt (fun r => e.symm (e (F s r))) t :=
        ContinuousAt.comp (g := e.symm) (f := fun r => e (F s r)) (x := t)
          (e.continuousAt_symm (e.map_source hsrc)) hc
      refine hsy.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ r in 𝓝 t, F s r ∈ e.source :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun r hr => (hbox s hs r hr).1
      filter_upwards [hev] with r hr
      exact (e.left_inv hr).symm
    have hcd := curveDiffAt_of_chart hcont he hsrc hd.differentiableAt
    show S.gA (F s) (vel (F s)) (vel (F s)) t = _
    rw [S.gA_vel_chart hcd he hsrc, hd.deriv]
    rfl
  set W := (Ioo (-η) η ×ˢ Ioo l r) ∩ (fun p : ℝ × ℝ => x p + p.1 ^ 2 • N p.2) ⁻¹' e.target with hWdef
  have hWo : IsOpen W := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => x p + p.1 ^ 2 • N p.2) (Ioo (-η) η ×ˢ Ioo l r) :=
      hxc.add ((continuousOn_fst.pow 2).smul (hNc.comp continuousOn_snd fun p hp => hp.2))
    exact hc.isOpen_inter_preimage hBo e.open_target
  have hW0 : ∀ t ∈ Icc a b, ((0 : ℝ), t) ∈ W := fun t ht =>
    ⟨⟨h0η, hIab t ht⟩, by simpa [hU] using hx0U t ht⟩
  obtain ⟨δW, hδW, hWbox⟩ := box_Icc hWo hW0
  -- the corrected slice in the chart
  have hcorr_chart : ∀ s t, (s, t) ∈ W →
      HasDerivAt (fun r => e (chartCorr e F ν L s r)) (u (s, t) + s ^ 2 • N' t) t ∧
      ContinuousAt (chartCorr e F ν L s) t ∧ chartCorr e F ν L s t ∈ e.source ∧
      e (chartCorr e F ν L s t) = x (s, t) + s ^ 2 • N t ∧
      (∀ᶠ r in 𝓝 t, (s, r) ∈ W) := by
    intro s t hW
    have hev : ∀ᶠ r in 𝓝 t, (s, r) ∈ W :=
      (Continuous.prodMk continuous_const continuous_id).continuousAt.preimage_mem_nhds
        (hWo.mem_nhds hW)
    have hloc : (fun r => e (chartCorr e F ν L s r)) =ᶠ[𝓝 t] fun r => x (s, r) + s ^ 2 • N r := by
      filter_upwards [hev] with r hr
      have hr2 : e (F s r) + (s ^ 2 * ν r) • L r ∈ e.target := by rw [mul_smul]; exact hr.2
      show e (e.symm (e (F s r) + (s ^ 2 * ν r) • L r)) = _
      rw [e.right_inv hr2, mul_smul]; rfl
    have hd : HasDerivAt (fun r => x (s, r) + s ^ 2 • N r) (u (s, t) + s ^ 2 • N' t) t :=
      (hbox s hW.1.1 t hW.1.2).2.1.add ((hNd t hW.1.2).const_smul (s ^ 2))
    have hT : e (F s t) + (s ^ 2 * ν t) • L t ∈ e.target := by
      rw [mul_smul]; exact hW.2
    refine ⟨hd.congr_of_eventuallyEq hloc, ?_, e.map_target hT, ?_, hev⟩
    · have hc : ContinuousAt (fun r => e (F s r) + (s ^ 2 * ν r) • L r) t := by
        have := hd.continuousAt
        refine this.congr_of_eventuallyEq ?_
        filter_upwards with r
        show e (F s r) + (s ^ 2 * ν r) • L r = x (s, r) + s ^ 2 • N r
        rw [mul_smul]; rfl
      exact ContinuousAt.comp (g := e.symm) (f := fun r => e (F s r) + (s ^ 2 * ν r) • L r) (x := t)
        (e.continuousAt_symm hT) hc
    · show e (e.symm (e (F s t) + (s ^ 2 * ν t) • L t)) = _
      rw [e.right_inv hT, mul_smul]; rfl
  have hdens' : ∀ s t, (s, t) ∈ W → famDensity S (chartCorr e F ν L) s t =
      M.g (x (s, t) + s ^ 2 • N t) (u (s, t) + s ^ 2 • N' t) (u (s, t) + s ^ 2 • N' t) := by
    intro s t hW
    obtain ⟨hd, hc, hsrc, heq, -⟩ := hcorr_chart s t hW
    have hcd := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
    show S.gA (chartCorr e F ν L s) (vel (chartCorr e F ν L s)) (vel (chartCorr e F ν L s)) t = _
    rw [S.gA_vel_chart hcd he hsrc, hd.deriv, heq]
  -- (a)
  have hTay := unif_taylor (D := fun s t => famDensity S F s t) (D₁ := D₁) (D₂ := D₂) hη hla hbr
    (fun s hs t ht => ⟨(hbox s hs t ht).2.2.1, (hbox s hs t ht).2.2.2⟩) hD₂c
  have hCor := unif_corr M (x := x) (u := u) (N := N) (N' := N') hxat huat
    (fun t ht => hNc.continuousAt (isOpen_Ioo.mem_nhds (hIab t ht))) hN'at hx0U
  have hA : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b,
      |famDensity S (chartCorr e F ν L) s t - s ^ 2 / 2 * (D₂ 0 t - 4 * ν' t)| ≤ ε * s ^ 2 := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hTay (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := hCor (ε / 2) (half_pos hε)
    refine ⟨min (min δ₁ δ₂) (min δW (η / 2)), lt_min (lt_min hδ₁ hδ₂) (lt_min hδW (by linarith)),
      fun s hs t ht => ?_⟩
    have hs1 : s ∈ Icc (-δ₁) δ₁ := abs_le.1 (hs.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hs2 : s ∈ Icc (-δ₂) δ₂ := abs_le.1 (hs.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hsW : s ∈ Icc (-δW) δW := abs_le.1 (hs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsη : s ∈ Ioo (-η) η := abs_lt.1 (lt_of_lt_of_le hs ((min_le_right _ _).trans
      ((min_le_right _ _).trans (by linarith))))
    have hW := hWbox s hsW t ht
    have e1 := h1 s hs1 t ht
    have e2 := h2 s hs2 t ht
    rw [hD0 t ht, hD10 t ht, hdens s hsη t (hIab t ht)] at e1
    rw [halg t ht] at e2
    rw [hdens' s t hW]
    calc _ = |(M.g (x (s, t) + s ^ 2 • N t) (u (s, t) + s ^ 2 • N' t) (u (s, t) + s ^ 2 • N' t) -
          M.g (x (s, t)) (u (s, t)) (u (s, t)) - s ^ 2 * (-2 * ν' t)) +
          (M.g (x (s, t)) (u (s, t)) (u (s, t)) - 0 - s * 0 - s ^ 2 / 2 * D₂ 0 t)| := by ring_nf
      _ ≤ ε / 2 * s ^ 2 + ε / 2 * s ^ 2 := (abs_add_le _ _).trans (add_le_add e2 e1)
      _ = ε * s ^ 2 := by ring
  refine ⟨hA, fun hneg hfut => ?_⟩
  -- (b) a uniform negative bound of the coefficient
  have hqc : ContinuousOn (fun t => D₂ 0 t - 4 * ν' t) (Icc a b) := by
    have h1 : ContinuousOn (fun t => D₂ 0 t) (Icc a b) :=
      hD₂c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨h0η, hIab t ht⟩
    have h2 : ContinuousOn ν' (Icc a b) := hν'c.mono fun t ht => hIab t ht
    exact h1.sub (continuousOn_const.mul h2)
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hqc
  set κ := -(D₂ 0 t₀ - 4 * ν' t₀) with hκdef
  have hκ : 0 < κ := by have := hneg t₀ ht₀; linarith
  have hle : ∀ t ∈ Icc a b, D₂ 0 t - 4 * ν' t ≤ -κ := fun t ht => by
    have := hmax ht; simp only [hκdef, neg_neg]; exact this
  obtain ⟨δA, hδA, hAδ⟩ := hA (κ / 4) (by linarith)
  -- the start pairing
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have haI := hIab a ha
  set P : ℝ → ℝ := fun s => M.g (x (s, a) + s ^ 2 • N a) (S.timeField e he (x (s, a) + s ^ 2 • N a))
    (u (s, a) + s ^ 2 • N' a) with hPdef
  have hPc : ContinuousAt P 0 := by
    have hl : ContinuousAt (fun s : ℝ => ((s, a) : ℝ × ℝ)) 0 :=
      (Continuous.prodMk continuous_id continuous_const).continuousAt
    have hxs : ContinuousAt (fun s : ℝ => x (s, a) + s ^ 2 • N a) 0 :=
      (ContinuousAt.comp (g := x) (f := fun s : ℝ => ((s, a) : ℝ × ℝ)) (x := 0) (hxat a ha) hl).add
        (by fun_prop)
    have hus : ContinuousAt (fun s : ℝ => u (s, a) + s ^ 2 • N' a) 0 :=
      (ContinuousAt.comp (g := u) (f := fun s : ℝ => ((s, a) : ℝ × ℝ)) (x := 0) (huat a ha) hl).add
        (by fun_prop)
    have hx00 : x (0, a) + (0 : ℝ) ^ 2 • N a = x (0, a) := by simp
    have hgc : ContinuousAt M.g (x (0, a) + (0 : ℝ) ^ 2 • N a) := by
      rw [hx00]; exact (M.contDiffAt_g (hx0U a ha)).continuousAt
    have hTc : ContinuousAt (S.timeField e he) (x (0, a) + (0 : ℝ) ^ 2 • N a) := by
      rw [hx00]
      exact (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds (hU ▸ hx0U a ha))
    have h1 := ContinuousAt.comp (g := M.g) (f := fun s : ℝ => x (s, a) + s ^ 2 • N a) (x := 0) hgc hxs
    have h2 := ContinuousAt.comp (g := S.timeField e he) (f := fun s : ℝ => x (s, a) + s ^ 2 • N a)
      (x := 0) hTc hxs
    exact (h1.clm_apply h2).clm_apply hus
  have hP0 : P 0 < 0 := by
    have hγa : γ a ∈ e.source := hγe a haI
    have hcd : CurveDiffAt (E := E) γ a := hγ.curveDiffAt S (hlrI haI)
    have hnull : (S.met (γ a)).g (chartAt E (γ a) (γ a)) (vel γ a) (vel γ a) ≤ 0 := by
      have h := hD0 a ha
      have hFγ : F 0 =ᶠ[𝓝 a] γ := Filter.mem_of_superset (isOpen_Ioo.mem_nhds haI)
        fun r hr => hF0 r hr
      have : famDensity S F 0 a = S.gA γ (vel γ) (vel γ) a := gA_vel_congr S hFγ
      rw [this] at h; exact h.le
    have hv0 : vel (E := E) γ a ≠ 0 := by
      intro h0
      have h' := hfut
      unfold LorentzSpacetimeC2.IsFutureVecC2 at h'
      rw [h0] at h'
      simp at h'
    have h := (S.isFutureVecC2_iff_chart hnull hv0 he hγa).1 hfut
    have htr : trD (chartAt E (γ a)) e (γ a) (vel γ a) = u (0, a) := by
      rw [hu0 a haI]
      show _ = deriv (fun r => e (γ r)) a
      rw [deriv_chart hcd he hγa]; rfl
    rw [htr] at h
    show M.g (x (0, a) + (0 : ℝ) ^ 2 • N a) (S.timeField e he (x (0, a) + (0 : ℝ) ^ 2 • N a))
      (u (0, a) + (0 : ℝ) ^ 2 • N' a) < 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero]
    rw [hx0 a haI]
    exact h
  obtain ⟨δP, hδP, hPδ⟩ := Metric.eventually_nhds_iff.1 (hPc.eventually (gt_mem_nhds hP0))
  refine ⟨min (min δA δP) (min δW (η / 2)), lt_min (lt_min hδA hδP) (lt_min hδW (by linarith)),
    fun s hs0 hs => ?_⟩
  have hsA : |s| < δA := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
  have hsP : dist s 0 < δP := by
    rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
  have hsW : s ∈ Icc (-δW) δW := abs_le.1 (hs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs2 : 0 < s ^ 2 := by positivity
  set c := chartCorr e F ν L s with hcdef
  have hneg' : ∀ t ∈ Icc a b, famDensity S (chartCorr e F ν L) s t < 0 := fun t ht => by
    have h := hAδ s hsA t ht
    have h2 := hle t ht
    have hb := (abs_le.1 h).2
    nlinarith
  -- `C¹` of the corrected slice on `[a,b]`
  have hc1 : ∀ t ∈ Icc a b, C1CurveAt (E := E) c t := by
    intro t ht
    obtain ⟨-, hc, hsrc, -, hev⟩ := hcorr_chart s t (hWbox s hsW t ht)
    have hW' : {r | (s, r) ∈ W} ∈ 𝓝 t := hev
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW'
    have hsub : ∀ r ∈ Ioo (t - ρ) (t + ρ), (s, r) ∈ W := fun r hr => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have hd : ∀ r ∈ Ioo (t - ρ) (t + ρ), HasDerivAt (fun r => e (c r)) (u (s, r) + s ^ 2 • N' r) r :=
      fun r hr => (hcorr_chart s r (hsub r hr)).1
    have hcont : ContinuousOn (fun r => u (s, r) + s ^ 2 • N' r) (Ioo (t - ρ) (t + ρ)) := by
      have h1 : ContinuousOn (fun r => u (s, r)) (Ioo (t - ρ) (t + ρ)) :=
        huc.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => (hsub r hr).1
      have h2 : ContinuousOn N' (Ioo (t - ρ) (t + ρ)) := hN'c.mono fun r hr => (hsub r hr).1.2
      exact h1.add (continuousOn_const.smul h2)
    exact c1CurveAt_of_chart he hc hsrc
      (c1_of_hasDerivAt_Ioo ⟨by linarith, by linarith⟩ hd hcont)
  -- future at the start
  have hfa : S.IsFutureVecC2 (c a) (vel c a) := by
    obtain ⟨hd, hc, hsrc, heq, -⟩ := hcorr_chart s a (hWbox s hsW a ha)
    have hcd : CurveDiffAt (E := E) c a := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
    have hneg0 := hneg' a ha
    have hv : (S.met (c a)).g (chartAt E (c a) (c a)) (vel c a) (vel c a) ≤ 0 := hneg0.le
    have hv0 : vel (E := E) c a ≠ 0 := by
      intro h0
      have : (S.met (c a)).g (chartAt E (c a) (c a)) (vel c a) (vel c a) = 0 := by rw [h0]; simp
      have h' : famDensity S (chartCorr e F ν L) s a = 0 := this
      linarith
    rw [S.isFutureVecC2_iff_chart hv hv0 he hsrc]
    have htr : trD (chartAt E (c a)) e (c a) (vel c a) = u (s, a) + s ^ 2 • N' a := by
      rw [← hd.deriv, deriv_chart hcd he hsrc]; rfl
    rw [htr, heq]
    exact hPδ hsP
  -- propagation (SG-37 G18 on the shifted slice)
  have hshift : S.IsFutureTimelikeC1On (fun r => c (a + r)) 0 (b - a) := by
    refine SG37Spec.chordTimelikeOfDensity S (fun r => c (a + r)) (b - a) (by linarith)
      (fun r hr => c1_shift (hc1 (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)) ?_ ?_
    · intro r hr
      have h := hneg' (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      show (S.met (c (a + r))).g (chartAt E (c (a + r)) (c (a + r))) (vel (fun r => c (a + r)) r)
        (vel (fun r => c (a + r)) r) < 0
      rw [vel_shift]; exact h
    · show S.IsFutureVecC2 (c (a + 0)) (vel (fun r => c (a + r)) 0)
      rw [vel_shift, add_zero]; exact hfa
  exact ⟨hab, ftl_shift S hshift⟩

end SG40Spec

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.SG40Spec.__p2m_sourceProof_655ed773e95dc4f0) := @SingularityLab.Geometry.SG40Spec.__p2m_sourceProof_655ed773e95dc4f0
