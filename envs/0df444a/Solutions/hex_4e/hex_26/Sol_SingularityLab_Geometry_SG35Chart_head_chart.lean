-- Prove2me | solution 1 for SingularityLab.Geometry.SG35Chart.head_chart
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:21:41.607753+00:00
-- url     : https://prove2.me/submissions/c2ea086a-e24a-4538-8dae-a845c3a56450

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
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_a8.hex_20.Def_SingularityLab_C2ProofContext_Geometry_SG35Chart
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_57.hex_1c.Thm_SingularityLab_Analysis_hasDerivAt_integral_of_sDeriv
import Theorems.hex_18.hex_46.Thm_SingularityLab_Geometry_LorentzMetricC2_sg35_second_var_algebra
import Theorems.hex_e3.hex_b4.Thm_SingularityLab_Geometry_SG35Chart_exists_box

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









set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
/-- **The head piece in one chart**: energy first and second variation with boundary terms. -/
private theorem __p2m_sourceProof_79e739845d5af985 (M : LorentzMetricC2 E) {G T V V' K₀ K₁ K₀' K₁' K₀'' K₁'' : ℝ → E}
    {τ a₀ b₀ ρ : ℝ} (hτ : 0 < τ) (ha : a₀ < 0) (hb : τ < b₀) (hρ : 0 < ρ)
    (hGU : ∀ t ∈ Ioo a₀ b₀, G t ∈ M.U)
    (hG : ∀ t ∈ Ioo a₀ b₀, HasDerivAt G (T t) t)
    (hT : ∀ t ∈ Ioo a₀ b₀, HasDerivAt T (-M.Γ (G t) (T t) (T t)) t)
    (hV : ∀ t ∈ Ioo a₀ b₀, HasDerivAt V (V' t) t) (hV' : ContinuousOn V' (Ioo a₀ b₀))
    (hK₀ : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀ (K₀' s) s)
    (hK₀' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀' (K₀'' s) s) (hK₀'' : ContinuousOn K₀'' (Ioo (-ρ) ρ))
    (hK₁ : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁ (K₁' s) s)
    (hK₁' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁' (K₁'' s) s) (hK₁'' : ContinuousOn K₁'' (Ioo (-ρ) ρ))
    (h00 : K₀ 0 = 0) (h01 : K₀' 0 = 0) (h10 : K₁ 0 = 0) (h11 : K₁' 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧
      (∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) (τ + δ), t ∈ Ioo a₀ b₀ ∧ phi G V K₀ K₁ τ s t ∈ M.U) ∧
      (∃ E₁ : ℝ → ℝ,
        (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun r => (1 / 2) * ∫ t in (0 : ℝ)..τ,
          M.g (phi G V K₀ K₁ τ r t) (uvel T V' K₀ K₁ τ r t) (uvel T V' K₀ K₁ τ r t)) (E₁ s) s) ∧
        E₁ 0 = M.g (G τ) (V τ) (T τ) - M.g (G 0) (V 0) (T 0) ∧
        HasDerivAt E₁ ((∫ t in (0 : ℝ)..τ,
            (M.g (G t) (V' t + M.Γ (G t) (T t) (V t)) (V' t + M.Γ (G t) (T t) (V t)) -
              M.g (G t) (M.riem (G t) (V t) (T t) (T t)) (V t))) +
          M.g (G τ) (K₁'' 0 + M.Γ (G τ) (V τ) (V τ)) (T τ) -
          M.g (G 0) (K₀'' 0 + M.Γ (G 0) (V 0) (V 0)) (T 0)) 0) ∧
      (∀ s ∈ Icc (-δ) δ, ContinuousOn (fun t => M.g (phi G V K₀ K₁ τ s t)
        (uvel T V' K₀ K₁ τ s t) (uvel T V' K₀ K₁ τ s t)) (Icc 0 τ)) := by
  -- continuity of the ingredients
  have cG : ContinuousOn G (Ioo a₀ b₀) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have cT : ContinuousOn T (Ioo a₀ b₀) := fun t ht => (hT t ht).continuousAt.continuousWithinAt
  have cV : ContinuousOn V (Ioo a₀ b₀) := fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have cK₀ : ContinuousOn K₀ (Ioo (-ρ) ρ) := fun s hs => (hK₀ s hs).continuousAt.continuousWithinAt
  have cK₁ : ContinuousOn K₁ (Ioo (-ρ) ρ) := fun s hs => (hK₁ s hs).continuousAt.continuousWithinAt
  have cK₀' : ContinuousOn K₀' (Ioo (-ρ) ρ) := fun s hs =>
    (hK₀' s hs).continuousAt.continuousWithinAt
  have cK₁' : ContinuousOn K₁' (Ioo (-ρ) ρ) := fun s hs =>
    (hK₁' s hs).continuousAt.continuousWithinAt
  set W₀ : Set (ℝ × ℝ) := Ioo (-ρ) ρ ×ˢ Ioo a₀ b₀ with hW₀
  have hW₀o : IsOpen W₀ := isOpen_Ioo.prod isOpen_Ioo
  have snd' : ∀ {f : ℝ → E}, ContinuousOn f (Ioo a₀ b₀) →
      ContinuousOn (fun q : ℝ × ℝ => f q.2) W₀ := fun hf =>
    hf.comp continuousOn_snd fun q hq => hq.2
  have fst' : ∀ {f : ℝ → E}, ContinuousOn f (Ioo (-ρ) ρ) →
      ContinuousOn (fun q : ℝ × ℝ => f q.1) W₀ := fun hf =>
    hf.comp continuousOn_fst fun q hq => hq.1
  have cfst : ContinuousOn (fun q : ℝ × ℝ => q.1) W₀ := continuousOn_fst
  have csnd : ContinuousOn (fun q : ℝ × ℝ => q.2) W₀ := continuousOn_snd
  have cΦ : ContinuousOn (fun q : ℝ × ℝ => phi G V K₀ K₁ τ q.1 q.2) W₀ := by
    simp only [phi]
    exact (((snd' cG).add (cfst.smul (snd' cV))).add
      ((continuousOn_const.sub (csnd.div_const τ)).smul (fst' cK₀))).add
      ((csnd.div_const τ).smul (fst' cK₁))
  -- the box
  set O : Set (ℝ × ℝ) := W₀ ∩ (fun q : ℝ × ℝ => phi G V K₀ K₁ τ q.1 q.2) ⁻¹' M.U with hO
  have hOo : IsOpen O := cΦ.isOpen_inter_preimage hW₀o M.isOpen_U
  have hK0 : ∀ t ∈ Icc 0 τ, ((0 : ℝ), t) ∈ O := fun t ht => by
    have ht' : t ∈ Ioo a₀ b₀ := ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
    refine ⟨⟨⟨by linarith, hρ⟩, ht'⟩, ?_⟩
    show phi G V K₀ K₁ τ 0 t ∈ M.U
    simp only [phi, h00, h10, zero_smul, smul_zero, add_zero]
    exact hGU t ht'
  obtain ⟨δ₀, hδ₀, hbox⟩ := exists_box hOo hτ.le hK0
  set δ := min δ₀ (ρ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδρ : δ < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hboxδ : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) (τ + δ), (s, t) ∈ O := fun s hs t ht =>
    hbox s ⟨le_trans (neg_le_neg (min_le_left _ _)) hs.1, le_trans hs.2 (min_le_left _ _)⟩ t
      ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1,
        le_trans ht.2 (by linarith [min_le_left δ₀ (ρ / 2)])⟩
  refine ⟨δ, hδ, hδρ, fun s hs t ht => ⟨(hboxδ s hs t ht).1.2, (hboxδ s hs t ht).2⟩, ?_⟩
  -- the derived families
  set Φ : ℝ → ℝ → E := phi G V K₀ K₁ τ with hΦdef
  set U : ℝ → ℝ → E := uvel T V' K₀ K₁ τ with hUdef
  set Φs : ℝ → ℝ → E := fun s t => V t + (1 - t / τ) • K₀' s + (t / τ) • K₁' s with hΦsdef
  set Φss : ℝ → ℝ → E := fun s t => (1 - t / τ) • K₀'' s + (t / τ) • K₁'' s with hΦssdef
  set Us : ℝ → ℝ → E := fun s t => V' t + (1 / τ) • (K₁' s - K₀' s) with hUsdef
  set Uss : ℝ → ℝ → E := fun s t => (1 / τ) • (K₁'' s - K₀'' s) with hUssdef
  set B : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc 0 τ with hBdef
  have hBW : B ⊆ W₀ := fun q hq => (hboxδ q.1 hq.1 q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1
  have hBU : ∀ q ∈ B, Φ q.1 q.2 ∈ M.U := fun q hq =>
    (hboxδ q.1 hq.1 q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2
  have hsρ : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-ρ) ρ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htI : ∀ t ∈ Icc 0 τ, t ∈ Ioo a₀ b₀ := fun t ht =>
    ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  -- continuity on the box
  have cU : ContinuousOn (fun q : ℝ × ℝ => U q.1 q.2) W₀ := by
    simp only [hUdef, uvel]
    exact ((snd' cT).add (cfst.smul (snd' hV'))).add (continuousOn_const.smul
      ((fst' cK₁).sub (fst' cK₀)))
  have cΦs : ContinuousOn (fun q : ℝ × ℝ => Φs q.1 q.2) W₀ := by
    simp only [hΦsdef]
    exact ((snd' cV).add ((continuousOn_const.sub (csnd.div_const τ)).smul (fst' cK₀'))).add
      ((csnd.div_const τ).smul (fst' cK₁'))
  have cΦss : ContinuousOn (fun q : ℝ × ℝ => Φss q.1 q.2) W₀ := by
    simp only [hΦssdef]
    exact ((continuousOn_const.sub (csnd.div_const τ)).smul (fst' hK₀'')).add
      ((csnd.div_const τ).smul (fst' hK₁''))
  have cUs : ContinuousOn (fun q : ℝ × ℝ => Us q.1 q.2) W₀ := by
    simp only [hUsdef]
    exact (snd' hV').add (continuousOn_const.smul ((fst' cK₁').sub (fst' cK₀')))
  have cUss : ContinuousOn (fun q : ℝ × ℝ => Uss q.1 q.2) W₀ := by
    simp only [hUssdef]
    exact continuousOn_const.smul ((fst' hK₁'').sub (fst' hK₀''))
  have cg : ContinuousOn M.g M.U := M.c2.continuousOn
  have cDg : ContinuousOn (fderiv ℝ M.g) M.U := M.contDiffOn_fderiv_g.continuousOn
  have cD2g : ContinuousOn (fderiv ℝ (fderiv ℝ M.g)) M.U :=
    M.contDiffOn_fderiv_g.continuousOn_fderiv_of_isOpen M.isOpen_U le_rfl
  have cgB := cg.comp (cΦ.mono hBW) hBU
  have cDgB := cDg.comp (cΦ.mono hBW) hBU
  have cD2gB := cD2g.comp (cΦ.mono hBW) hBU
  set e : ℝ × ℝ → ℝ := fun q => M.g (Φ q.1 q.2) (U q.1 q.2) (U q.1 q.2) with hedef
  set e₁ : ℝ × ℝ → ℝ := fun q => fderiv ℝ M.g (Φ q.1 q.2) (Φs q.1 q.2) (U q.1 q.2) (U q.1 q.2) +
    2 * M.g (Φ q.1 q.2) (Us q.1 q.2) (U q.1 q.2) with he₁def
  set e₂ : ℝ × ℝ → ℝ := fun q =>
    fderiv ℝ (fderiv ℝ M.g) (Φ q.1 q.2) (Φs q.1 q.2) (Φs q.1 q.2) (U q.1 q.2) (U q.1 q.2) +
      fderiv ℝ M.g (Φ q.1 q.2) (Φss q.1 q.2) (U q.1 q.2) (U q.1 q.2) +
      2 * fderiv ℝ M.g (Φ q.1 q.2) (Φs q.1 q.2) (Us q.1 q.2) (U q.1 q.2) +
      2 * (fderiv ℝ M.g (Φ q.1 q.2) (Φs q.1 q.2) (Us q.1 q.2) (U q.1 q.2) +
        M.g (Φ q.1 q.2) (Uss q.1 q.2) (U q.1 q.2) + M.g (Φ q.1 q.2) (Us q.1 q.2) (Us q.1 q.2))
    with he₂def
  have ce : ContinuousOn e B := (cgB.clm_apply (cU.mono hBW)).clm_apply (cU.mono hBW)
  have ce₁ : ContinuousOn e₁ B :=
    (((cDgB.clm_apply (cΦs.mono hBW)).clm_apply (cU.mono hBW)).clm_apply (cU.mono hBW)).add
      (continuousOn_const.mul ((cgB.clm_apply (cUs.mono hBW)).clm_apply (cU.mono hBW)))
  have ce₂ : ContinuousOn e₂ B := by
    have t1 := (((cD2gB.clm_apply (cΦs.mono hBW)).clm_apply (cΦs.mono hBW)).clm_apply
      (cU.mono hBW)).clm_apply (cU.mono hBW)
    have t2 := ((cDgB.clm_apply (cΦss.mono hBW)).clm_apply (cU.mono hBW)).clm_apply (cU.mono hBW)
    have t3 := ((cDgB.clm_apply (cΦs.mono hBW)).clm_apply (cUs.mono hBW)).clm_apply (cU.mono hBW)
    have t4 := (cgB.clm_apply (cUss.mono hBW)).clm_apply (cU.mono hBW)
    have t5 := (cgB.clm_apply (cUs.mono hBW)).clm_apply (cUs.mono hBW)
    exact ((t1.add t2).add (continuousOn_const.mul t3)).add
      (continuousOn_const.mul ((t3.add t4).add t5))
  -- `s`-derivatives
  have dΦ : ∀ s ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun r => Φ r t) (Φs s t) s := fun s hs t => by
    have h := ((((hasDerivAt_id s).smul_const (V t)).const_add (G t)).add
      ((hK₀ s (hsρ s hs)).const_smul (1 - t / τ))).add ((hK₁ s (hsρ s hs)).const_smul (t / τ))
    exact h.congr_deriv (by simp [hΦsdef])
  have dΦs : ∀ s ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun r => Φs r t) (Φss s t) s :=
    fun s hs t => by
    have h := (((hK₀' s (hsρ s hs)).const_smul (1 - t / τ)).const_add (V t)).add
      ((hK₁' s (hsρ s hs)).const_smul (t / τ))
    exact h.congr_deriv (by simp [hΦssdef])
  have dU : ∀ s ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun r => U r t) (Us s t) s := fun s hs t => by
    have h := (((hasDerivAt_id s).smul_const (V' t)).const_add (T t)).add
      (((hK₁ s (hsρ s hs)).sub (hK₀ s (hsρ s hs))).const_smul (1 / τ))
    exact h.congr_deriv (by simp [hUsdef])
  have dUs : ∀ s ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun r => Us r t) (Uss s t) s :=
    fun s hs t => by
    have h := ((((hK₁' s (hsρ s hs)).sub (hK₀' s (hsρ s hs))).const_smul (1 / τ))).const_add (V' t)
    exact h.congr_deriv (by simp [hUssdef])
  have hmemU : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 τ, Φ s t ∈ M.U := fun s hs t ht =>
    hBU (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩
  have de : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 τ, HasDerivAt (fun r => e (r, t)) (e₁ (s, t)) s :=
    fun s hs t ht => M.sg35_hasDerivAt_gUU (hmemU s hs t ht) (dΦ s hs t) (dU s hs t)
  have de₁ : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 τ, HasDerivAt (fun r => e₁ (r, t)) (e₂ (s, t)) s :=
    fun s hs t ht => M.sg35_hasDerivAt_e1 (hmemU s hs t ht) (dΦ s hs t) (dΦs s hs t) (dU s hs t)
      (dUs s hs t)
  set E₁ : ℝ → ℝ := fun s => (1 / 2) * ∫ t in (0 : ℝ)..τ, e₁ (s, t) with hE₁def
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  -- values at `s = 0`
  have hτ0 : τ ≠ 0 := hτ.ne'
  have v0 : ∀ t, Φ 0 t = G t ∧ Φs 0 t = V t ∧ U 0 t = T t ∧ Us 0 t = V' t := fun t => by
    simp [hΦdef, hΦsdef, hUdef, hUsdef, phi, uvel, h00, h01, h10, h11]
  have cIcc : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f B →
      ContinuousOn (fun t => f (0, t)) (Icc 0 τ) := fun hf =>
    hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨by linarith, hδ.le⟩, ht⟩
  set I := Ioo a₀ b₀ with hIdef
  have hIcc : Icc 0 τ ⊆ I := fun t ht => htI t ht
  have cgG : ContinuousOn (fun t => M.g (G t)) I := cg.comp cG hGU
  have cDgG : ContinuousOn (fun t => fderiv ℝ M.g (G t)) I := cDg.comp cG hGU
  have cΓG : ContinuousOn (fun t => M.Γ (G t)) I := M.contDiffOn_Γ.continuousOn.comp cG hGU
  have cDΓG : ContinuousOn (fun t => fderiv ℝ M.Γ (G t)) I := M.continuousOn_fderiv_Γ.comp cG hGU
  refine ⟨⟨E₁, fun s hs => ?_, ?_, ?_⟩, fun s hs => ?_⟩
  · exact (Analysis.hasDerivAt_integral_of_sDeriv hτ.le ce ce₁ de hs).const_mul (1 / 2)
  · -- first variation
    set f : ℝ → ℝ := fun t => M.g (G t) (V t) (T t) with hfdef
    have hf : ∀ t ∈ Icc 0 τ, HasDerivAt f ((1 / 2) * e₁ (0, t)) t := fun t ht => by
      have hx := hGU t (htI t ht)
      have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (T t)) t :=
        (M.differentiableAt_g hx).hasFDerivAt.comp_hasDerivAt t (hG t (htI t ht))
      refine ((hg.clm_apply (hV t (htI t ht))).clm_apply (hT t (htI t ht))).congr_deriv ?_
      obtain ⟨a1, a2, a3, a4⟩ := v0 t
      simp only [he₁def, a1, a2, a3, a4, _root_.add_apply, map_neg]
      have c1 := M.compat hx (V t) (T t) (T t)
      have c2 := M.compat hx (T t) (V t) (T t)
      rw [M.Γ_symm hx (T t) (V t)] at c2
      have s1 := M.symm hx (T t) (M.Γ (G t) (V t) (T t))
      linear_combination c2 - c1 / 2 - s1 / 2
    have hint : IntervalIntegrable (fun t => (1 / 2) * e₁ (0, t)) MeasureTheory.volume 0 τ :=
      (continuousOn_const.mul (cIcc ce₁)).intervalIntegrable_of_Icc hτ.le
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hf t (by rwa [uIcc_of_le hτ.le] at ht)) hint
    simp only [hE₁def]
    rw [← intervalIntegral.integral_const_mul, this]
  · -- second variation
    set κ : ℝ → E := fun t => Φss 0 t with hκdef
    set A : ℝ → E := fun t => κ t + M.Γ (G t) (V t) (V t) with hAdef
    set A' : ℝ → E := fun t => Uss 0 t + fderiv ℝ M.Γ (G t) (T t) (V t) (V t) +
      M.Γ (G t) (V' t) (V t) + M.Γ (G t) (V t) (V' t) with hA'def
    set h : ℝ → ℝ := fun t => M.g (G t) (A t) (T t) with hhdef
    set h' : ℝ → ℝ := fun t => fderiv ℝ M.g (G t) (T t) (A t) (T t) + M.g (G t) (A' t) (T t) +
      M.g (G t) (A t) (-M.Γ (G t) (T t) (T t)) with hh'def
    have dκ : ∀ t, HasDerivAt κ (Uss 0 t) t := fun t => by
      have h3 := (((hasDerivAt_id t).div_const τ).const_sub 1).smul_const (K₀'' 0)
      have h4 := ((hasDerivAt_id t).div_const τ).smul_const (K₁'' 0)
      refine (h3.add h4).congr_deriv ?_
      simp only [hUssdef, smul_sub, neg_smul]
      simp
      abel
    have dA : ∀ t ∈ I, HasDerivAt A (A' t) t := fun t ht => by
      have hΓ : HasDerivAt (fun r => M.Γ (G r)) (fderiv ℝ M.Γ (G t) (T t)) t :=
        (M.differentiableAt_Γ (hGU t ht)).hasFDerivAt.comp_hasDerivAt t (hG t ht)
      refine ((dκ t).add ((hΓ.clm_apply (hV t ht)).clm_apply (hV t ht))).congr_deriv ?_
      simp only [hA'def, _root_.add_apply]
      abel
    have dh : ∀ t ∈ I, HasDerivAt h (h' t) t := fun t ht => by
      have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (T t)) t :=
        (M.differentiableAt_g (hGU t ht)).hasFDerivAt.comp_hasDerivAt t (hG t ht)
      refine ((hg.clm_apply (dA t ht)).clm_apply (hT t ht)).congr_deriv ?_
      simp only [hh'def, _root_.add_apply]
    have cκ : ContinuousOn κ I := fun t _ => (dκ t).continuousAt.continuousWithinAt
    have cA : ContinuousOn A I := cκ.add ((cΓG.clm_apply cV).clm_apply cV)
    have cUss0 : ContinuousOn (fun t => Uss 0 t) I := continuousOn_const
    have cA' : ContinuousOn A' I :=
      ((cUss0.add (((cDΓG.clm_apply cT).clm_apply cV).clm_apply cV)).add
        ((cΓG.clm_apply hV').clm_apply cV)).add ((cΓG.clm_apply cV).clm_apply hV')
    have ch' : ContinuousOn h' I :=
      ((((cDgG.clm_apply cT).clm_apply cA).clm_apply cT).add ((cgG.clm_apply cA').clm_apply cT)).add
        ((cgG.clm_apply cA).clm_apply ((cΓG.clm_apply cT).clm_apply cT).neg)
    have ih' : IntervalIntegrable h' MeasureTheory.volume 0 τ :=
      (ch'.mono hIcc).intervalIntegrable_of_Icc hτ.le
    have ie₂ : IntervalIntegrable (fun t => (1 / 2) * e₂ (0, t)) MeasureTheory.volume 0 τ :=
      (continuousOn_const.mul (cIcc ce₂)).intervalIntegrable_of_Icc hτ.le
    have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => dh t (hIcc (by rwa [uIcc_of_le hτ.le] at ht))) ih'
    have hpt : ∀ t ∈ uIcc 0 τ,
        (M.g (G t) (V' t + M.Γ (G t) (T t) (V t)) (V' t + M.Γ (G t) (T t) (V t)) -
          M.g (G t) (M.riem (G t) (V t) (T t) (T t)) (V t)) = (1 / 2) * e₂ (0, t) - h' t := by
      intro t ht
      rw [uIcc_of_le hτ.le] at ht
      have hx := hGU t (htI t ht)
      have alg := M.sg35_second_var_algebra hx (T t) (V t) (V' t) (κ t) (Uss 0 t)
      obtain ⟨a1, a2, a3, a4⟩ := v0 t
      simp only [he₂def, hh'def, hAdef, hA'def, a1, a2, a3, a4, map_neg]
      simp only [hκdef] at alg
      linear_combination -alg
    have hA0 : A 0 = K₀'' 0 + M.Γ (G 0) (V 0) (V 0) := by
      simp [hAdef, hκdef, hΦssdef]
    have hAτ : A τ = K₁'' 0 + M.Γ (G τ) (V τ) (V τ) := by
      simp [hAdef, hκdef, hΦssdef, div_self hτ0]
    have key := (Analysis.hasDerivAt_integral_of_sDeriv hτ.le ce₁ ce₂ de₁ h0δ).const_mul (1 / 2)
    refine key.congr_deriv ?_
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_sub ie₂ ih', FTC,
      intervalIntegral.integral_const_mul]
    simp only [hhdef, hA0, hAτ]
    ring
  · have hmaps : MapsTo (fun t : ℝ => (s, t)) (Icc 0 τ) B := fun t ht => Set.mk_mem_prod hs ht
    have hcomp : ContinuousOn (fun t => e (s, t)) (Icc 0 τ) :=
      ce.comp (continuousOn_const.prodMk continuousOn_id) hmaps
    exact hcomp

end SG35Chart

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.SG35Chart.__p2m_sourceProof_79e739845d5af985) := @SingularityLab.Geometry.SG35Chart.__p2m_sourceProof_79e739845d5af985
