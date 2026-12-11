-- Prove2me | solution 1 for SingularityLab.Geometry.SG40Spec.head_box
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:22:40.881321+00:00
-- url     : https://prove2.me/submissions/93246908-298a-4c1b-b53a-e56c9d80ae83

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
import Theorems.hex_05.hex_87.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_contDiffAt_radialZeta
import Theorems.hex_e3.hex_b4.Thm_SingularityLab_Geometry_SG35Chart_exists_box
import Theorems.hex_1b.hex_71.Thm_SingularityLab_Geometry_SG35Spec_joinCorr_props
import Theorems.hex_2c.hex_36.Thm_SingularityLab_Geometry_SG35Spec_startCorr_props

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

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}









private theorem contDiffOn_fderiv_g : ContDiffOn ℝ 1 (fderiv ℝ M.g) M.U :=
  fun _ hx => (M.contDiffAt_fderiv_g hx).contDiffWithinAt



variable [FiniteDimensional ℝ E]

















private theorem contDiffOn_Γ : ContDiffOn ℝ 1 M.Γ M.U :=
  fun _ hx => (M.contDiffAt_Γ hx).contDiffWithinAt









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















end SG35Spec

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





















set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 8000000 in
private theorem __p2m_sourceProof_2c5b9a06e4cc3a6a (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀)) (hτ : 0 < τ)
    (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) :
    ∃ (η l r : ℝ) (D₁ D₂ : ℝ → ℝ → ℝ), 0 < η ∧ l < 0 ∧ τ < r ∧ Ioo l r ⊆ normalDom S σ ℓ u₀ ∧
      (∀ t ∈ Ioo l r, headVar S σ ℓ u₀ w V τ 0 t = normalGeo S σ ℓ u₀ t) ∧
      (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo l r,
        headVar S σ ℓ u₀ w V τ s t ∈ (chartAt E (σ u₀)).source ∧
        HasDerivAt (fun r' => chartAt E (σ u₀) (headVar S σ ℓ u₀ w V τ s r'))
          (famVelRead (chartAt E (σ u₀)) (fun s t => headVar S σ ℓ u₀ w V τ s t) (s, t)) t ∧
        HasDerivAt (fun σ' => famDensity S (fun s t => headVar S σ ℓ u₀ w V τ s t) σ' t)
          (D₁ s t) s ∧
        HasDerivAt (fun σ' => D₁ σ' t) (D₂ s t) s) ∧
      ContinuousOn (famRead (chartAt E (σ u₀)) (fun s t => headVar S σ ℓ u₀ w V τ s t))
        (Ioo (-η) η ×ˢ Ioo l r) ∧
      ContinuousOn (famVelRead (chartAt E (σ u₀)) (fun s t => headVar S σ ℓ u₀ w V τ s t))
        (Ioo (-η) η ×ˢ Ioo l r) ∧
      ContinuousOn (fun p : ℝ × ℝ => D₂ p.1 p.2) (Ioo (-η) η ×ˢ Ioo l r) ∧
      ContinuousOn (fun p : ℝ × ℝ => D₁ p.1 p.2) (Ioo (-η) η ×ˢ Ioo l r) := by
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  set M := S.metric c hc with hMdef
  have hdom : M.U = c.target := S.domain c hc
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hIccD : Icc 0 τ ⊆ normalDom S σ ℓ u₀ := hγ.2.1.Icc_subset h0D hτD
  have hγc : ContinuousOn γ (normalDom S σ ℓ u₀) := fun t ht =>
    (hγ.continuousAt S ht).continuousWithinAt
  obtain ⟨η₀, hη₀, hηA⟩ := SG35Spec.exists_Icc_sub (hγc.isOpen_inter_preimage hγ.1 c.open_source)
    hτ.le (fun t ht => ⟨hIccD ht, hsrc t ht⟩)
  set I := Ioo (-η₀) (τ + η₀) with hIdef
  have hIA : ∀ t ∈ I, t ∈ normalDom S σ ℓ u₀ ∧ γ t ∈ c.source := fun t ht =>
    hηA (Ioo_subset_Icc_self ht)
  have hGgeo : M.IsGeodesic (fun t => c (γ t)) I :=
    hγ.chart S hc isOpen_Ioo isPreconnected_Ioo ⟨0, by constructor <;> linarith⟩
      (fun t ht => (hIA t ht).1) (fun t ht => (hIA t ht).2)
  have hVc : ∀ t ∈ I, ContDiffAt ℝ 1 (rep c γ V) t := fun t ht =>
    (S.contDiffAt_radialZeta hγ hV hc (hIA t ht).1 (hIA t ht).2).snd
  have hVcOn : ContDiffOn ℝ 1 (rep c γ V) I := fun t ht => (hVc t ht).contDiffWithinAt
  have hV'c : ContinuousOn (deriv (rep c γ V)) I :=
    hVcOn.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨ρ₀, hρ₀, hK0, hK0c, hK00, hK01⟩ := startCorr_props S hσ w
  obtain ⟨ε₁, hε₁, hK1, hK1d0, hq0⟩ := joinCorr_props S (γ := γ) (τ := τ) hc
    (hsrc τ ⟨hτ.le, le_rfl⟩) V
  set qc : ℝ → E := fun r => c (S.radialVar γ V r τ) with hqcdef
  set ρ := min ρ₀ ε₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hε₁
  have hρ₀' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ρ₀) ρ₀ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hε₁' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ε₁) ε₁ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  -- the correction data
  set K₀ := startCorr (E := E) σ u₀ w with hK₀def
  set K₀' : ℝ → E := fun s => fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) w - surfTan σ u₀ w
  set K₀'' : ℝ → E := fun s => fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + s • w) w w
  set K₁ := joinCorr S σ ℓ u₀ V τ with hK₁def
  set K₁' : ℝ → E := fun s => deriv qc s - rep c γ V τ
  set K₁'' : ℝ → E := fun s => -M.Γ (qc s) (deriv qc s) (deriv qc s)
  have dK0 : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀ (K₀' s) s := fun s hs => (hK0 s (hρ₀' s hs)).2.1
  have dK0' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀' (K₀'' s) s := fun s hs => (hK0 s (hρ₀' s hs)).2.2
  have dK1 : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁ (K₁' s) s := fun s hs => by
    have h := ((hK1 s (hε₁' s hs)).2.2.1.sub_const (c (γ τ))).sub
      ((hasDerivAt_id s).smul_const (rep c γ V τ))
    exact h.congr_deriv (by simp only [one_smul]; rfl)
  have dK1' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁' (K₁'' s) s := fun s hs =>
    (hK1 s (hε₁' s hs)).2.2.2.sub_const _
  have cK0'' : ContinuousOn K₀'' (Ioo (-ρ) ρ) := hK0c.mono fun s hs => hρ₀' s hs
  have cK1'' : ContinuousOn K₁'' (Ioo (-ρ) ρ) := by
    have cq : ContinuousOn qc (Ioo (-ρ) ρ) := fun s hs =>
      (hK1 s (hε₁' s hs)).2.2.1.continuousAt.continuousWithinAt
    have cq' : ContinuousOn (deriv qc) (Ioo (-ρ) ρ) := fun s hs =>
      (hK1 s (hε₁' s hs)).2.2.2.continuousAt.continuousWithinAt
    have cΓ := M.contDiffOn_Γ.continuousOn.comp cq fun s hs => (hK1 s (hε₁' s hs)).2.1
    exact ((cΓ.clm_apply cq').clm_apply cq').neg
  have cK0 : ContinuousOn K₀ (Ioo (-ρ) ρ) := fun s hs => (dK0 s hs).continuousAt.continuousWithinAt
  have cK0' : ContinuousOn K₀' (Ioo (-ρ) ρ) := fun s hs => (dK0' s hs).continuousAt.continuousWithinAt
  have cK1 : ContinuousOn K₁ (Ioo (-ρ) ρ) := fun s hs => (dK1 s hs).continuousAt.continuousWithinAt
  have cK1' : ContinuousOn K₁' (Ioo (-ρ) ρ) := fun s hs => (dK1' s hs).continuousAt.continuousWithinAt
  have hK10 : K₁ 0 = 0 := by
    show c (S.radialVar γ V 0 τ) - c (γ τ) - (0 : ℝ) • rep c γ V τ = 0
    rw [hq0, sub_self, zero_smul, sub_zero]
  -- the chart family and its `t`-velocity
  set G : ℝ → E := fun t => c (γ t) with hGdef
  set Vc : ℝ → E := rep c γ V with hVcdef
  set Φ : ℝ → ℝ → E := fun s t => G t + s • Vc t + (1 - t / τ) • K₀ s + (t / τ) • K₁ s with hΦdef
  set U : ℝ → ℝ → E := fun s t => deriv G t + s • deriv Vc t + (1 / τ) • (K₁ s - K₀ s) with hUdef
  set Φ₁ : ℝ → ℝ → E := fun s t => Vc t + (1 - t / τ) • K₀' s + (t / τ) • K₁' s with hΦ₁def
  set Φ₂ : ℝ → ℝ → E := fun s t => (1 - t / τ) • K₀'' s + (t / τ) • K₁'' s with hΦ₂def
  set U₁ : ℝ → ℝ → E := fun s t => deriv Vc t + (1 / τ) • (K₁' s - K₀' s) with hU₁def
  set U₂ : ℝ → ℝ → E := fun s t => (1 / τ) • (K₁'' s - K₀'' s) with hU₂def
  have hΦeq : ∀ s t, headVar S σ ℓ u₀ w V τ s t = c.symm (Φ s t) := fun s t => rfl
  set B₀ := Ioo (-ρ) ρ ×ˢ I with hB₀
  have hB₀o : IsOpen B₀ := isOpen_Ioo.prod isOpen_Ioo
  have cG : ContinuousOn G I := fun t ht => (hGgeo.hasDerivAt t ht).continuousAt.continuousWithinAt
  have cT : ContinuousOn (deriv G) I := fun t ht =>
    (hGgeo.hasDerivAt_deriv t ht).continuousAt.continuousWithinAt
  have cV : ContinuousOn Vc I := fun t ht => (hVc t ht).continuousAt.continuousWithinAt
  have snd' : ∀ {f : ℝ → E}, ContinuousOn f I → ContinuousOn (fun q : ℝ × ℝ => f q.2) B₀ := fun hf =>
    hf.comp continuousOn_snd fun q hq => hq.2
  have fst' : ∀ {f : ℝ → E}, ContinuousOn f (Ioo (-ρ) ρ) →
      ContinuousOn (fun q : ℝ × ℝ => f q.1) B₀ := fun hf => hf.comp continuousOn_fst fun q hq => hq.1
  have cs : ContinuousOn (fun q : ℝ × ℝ => q.1) B₀ := continuousOn_fst
  have ct : ContinuousOn (fun q : ℝ × ℝ => q.2) B₀ := continuousOn_snd
  have cΦ : ContinuousOn (fun q : ℝ × ℝ => Φ q.1 q.2) B₀ :=
    (((snd' cG).add (cs.smul (snd' cV))).add ((continuousOn_const.sub (ct.div_const τ)).smul
      (fst' cK0))).add ((ct.div_const τ).smul (fst' cK1))
  have cU : ContinuousOn (fun q : ℝ × ℝ => U q.1 q.2) B₀ :=
    ((snd' cT).add (cs.smul (snd' hV'c))).add (continuousOn_const.smul ((fst' cK1).sub (fst' cK0)))
  have cΦ₁ : ContinuousOn (fun q : ℝ × ℝ => Φ₁ q.1 q.2) B₀ :=
    ((snd' cV).add ((continuousOn_const.sub (ct.div_const τ)).smul (fst' cK0'))).add
      ((ct.div_const τ).smul (fst' cK1'))
  have cΦ₂ : ContinuousOn (fun q : ℝ × ℝ => Φ₂ q.1 q.2) B₀ :=
    ((continuousOn_const.sub (ct.div_const τ)).smul (fst' cK0'')).add
      ((ct.div_const τ).smul (fst' cK1''))
  have cU₁ : ContinuousOn (fun q : ℝ × ℝ => U₁ q.1 q.2) B₀ :=
    (snd' hV'c).add (continuousOn_const.smul ((fst' cK1').sub (fst' cK0')))
  have cU₂ : ContinuousOn (fun q : ℝ × ℝ => U₂ q.1 q.2) B₀ :=
    continuousOn_const.smul ((fst' cK1'').sub (fst' cK0''))
  have hO := cΦ.isOpen_inter_preimage hB₀o c.open_target
  obtain ⟨δ, hδ, hbox⟩ := SG35Chart.exists_box hO hτ.le fun t ht =>
    ⟨⟨⟨by linarith, hρ⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, by
      show G t + (0 : ℝ) • Vc t + (1 - t / τ) • K₀ 0 + (t / τ) • K₁ 0 ∈ c.target
      rw [hK00, hK10]; simp only [zero_smul, add_zero, smul_zero]
      exact c.map_source (hsrc t ht)⟩
  set B := Ioo (-δ) δ ×ˢ Ioo (-δ) (τ + δ) with hBdef
  have hin : ∀ p ∈ B, p ∈ B₀ ∩ (fun q : ℝ × ℝ => Φ q.1 q.2) ⁻¹' c.target := fun p hp =>
    hbox p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hBsub : B ⊆ B₀ := fun p hp => (hin p hp).1
  -- `t`-derivatives
  have hdt : ∀ s, ∀ t ∈ I, HasDerivAt (fun r => Φ s r) (U s t) t := fun s t ht =>
    SG35Chart.hasDerivAt_phi_t (hGgeo.hasDerivAt t ht)
      ((hVc t ht).differentiableAt (by norm_num)).hasDerivAt
  have hloc : ∀ p ∈ B, (fun r => c (headVar S σ ℓ u₀ w V τ p.1 r)) =ᶠ[𝓝 p.2] fun r => Φ p.1 r :=
    fun p hp => by
      have hev : ∀ᶠ r in 𝓝 p.2, (p.1, r) ∈ B :=
        (Continuous.prodMk continuous_const continuous_id).continuousAt.preimage_mem_nhds
          (hBo.mem_nhds hp)
      filter_upwards [hev] with r hr
      rw [hΦeq]; exact c.right_inv (hin _ hr).2
  have hvel : ∀ p ∈ B, famVelRead c (fun s t => headVar S σ ℓ u₀ w V τ s t) p = U p.1 p.2 :=
    fun p hp => ((hdt p.1 p.2 (hBsub hp).2).congr_of_eventuallyEq (hloc p hp)).deriv
  have hread : ∀ p ∈ B, famRead c (fun s t => headVar S σ ℓ u₀ w V τ s t) p = Φ p.1 p.2 :=
    fun p hp => by show c (c.symm (Φ p.1 p.2)) = _; exact c.right_inv (hin p hp).2
  -- the density in the chart
  have hdens : ∀ p ∈ B, famDensity S (fun s t => headVar S σ ℓ u₀ w V τ s t) p.1 p.2 =
      M.g (Φ p.1 p.2) (U p.1 p.2) (U p.1 p.2) := fun p hp => by
    have hd := (hdt p.1 p.2 (hBsub hp).2).congr_of_eventuallyEq (hloc p hp)
    have hsrc' : headVar S σ ℓ u₀ w V τ p.1 p.2 ∈ c.source := c.map_target (hin p hp).2
    have hcont : ContinuousAt (fun r => headVar S σ ℓ u₀ w V τ p.1 r) p.2 := by
      have hsy : ContinuousAt (fun r => c.symm (Φ p.1 r)) p.2 :=
        ContinuousAt.comp (g := c.symm) (f := fun r => Φ p.1 r) (x := p.2)
          (c.continuousAt_symm (hin p hp).2) (hdt p.1 p.2 (hBsub hp).2).continuousAt
      exact hsy
    have hcd := curveDiffAt_of_chart hcont hc hsrc' hd.differentiableAt
    show S.gA _ (vel _) (vel _) p.2 = _
    rw [S.gA_vel_chart hcd hc hsrc', hd.deriv]
    show M.g (c (c.symm (Φ p.1 p.2))) _ _ = _
    rw [c.right_inv (hin p hp).2]
  -- `s`-derivatives of the chart data
  have hΦs : ∀ t, ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun σ' => Φ σ' t) (Φ₁ s t) s := fun t s hs => by
    have h := (((hasDerivAt_id s).smul_const (Vc t)).const_add (G t)).add
      ((dK0 s hs).const_smul (1 - t / τ)) |>.add ((dK1 s hs).const_smul (t / τ))
    exact h.congr_deriv (by simp [hΦ₁def])
  have hΦ₁s : ∀ t, ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun σ' => Φ₁ σ' t) (Φ₂ s t) s := fun t s hs => by
    have h := (((dK0' s hs).const_smul (1 - t / τ)).const_add (Vc t)).add
      ((dK1' s hs).const_smul (t / τ))
    exact h.congr_deriv (by simp [hΦ₂def])
  have hUs : ∀ t, ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun σ' => U σ' t) (U₁ s t) s := fun t s hs => by
    have h := (((hasDerivAt_id s).smul_const (deriv Vc t)).const_add (deriv G t)).add
      (((dK1 s hs).sub (dK0 s hs)).const_smul (1 / τ))
    exact h.congr_deriv (by simp [hU₁def])
  have hU₁s : ∀ t, ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun σ' => U₁ σ' t) (U₂ s t) s := fun t s hs => by
    have h := (((dK1' s hs).sub (dK0' s hs)).const_smul (1 / τ)).const_add (deriv Vc t)
    exact h.congr_deriv (by simp [hU₂def])
  have hΦU : ∀ p ∈ B, Φ p.1 p.2 ∈ M.U := fun p hp => by rw [hdom]; exact (hin p hp).2
  have hgd : ∀ y ∈ M.U, HasFDerivAt M.g (fderiv ℝ M.g y) y := fun y hy =>
    ((M.contDiffAt_g hy).differentiableAt (by norm_num)).hasFDerivAt
  have hDgd : ∀ y ∈ M.U, HasFDerivAt (fderiv ℝ M.g) (fderiv ℝ (fderiv ℝ M.g) y) y := fun y hy =>
    ((M.contDiffOn_fderiv_g.contDiffAt (M.isOpen_U.mem_nhds hy)).differentiableAt
      one_ne_zero).hasFDerivAt
  set D₁ : ℝ → ℝ → ℝ := fun s t =>
    (fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U s t) + M.g (Φ s t) (U₁ s t)) (U s t) +
      M.g (Φ s t) (U s t) (U₁ s t) with hD₁def
  set D₂ : ℝ → ℝ → ℝ := fun s t =>
    (((fderiv ℝ (fderiv ℝ M.g) (Φ s t) (Φ₁ s t) (Φ₁ s t) + fderiv ℝ M.g (Φ s t) (Φ₂ s t)) (U s t) +
        fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U₁ s t) + (fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U₁ s t) +
          M.g (Φ s t) (U₂ s t))) (U s t) +
      (fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U s t) + M.g (Φ s t) (U₁ s t)) (U₁ s t)) +
    ((fderiv ℝ M.g (Φ s t) (Φ₁ s t) (U s t) + M.g (Φ s t) (U₁ s t)) (U₁ s t) +
      M.g (Φ s t) (U s t) (U₂ s t)) with hD₂def
  have hsd : ∀ p ∈ B, HasDerivAt (fun σ' => M.g (Φ σ' p.2) (U σ' p.2) (U σ' p.2)) (D₁ p.1 p.2) p.1 ∧
      HasDerivAt (fun σ' => D₁ σ' p.2) (D₂ p.1 p.2) p.1 := fun p hp => by
    obtain ⟨⟨hs, ht⟩, -⟩ := hin p hp
    have hg := (hgd _ (hΦU p hp)).comp_hasDerivAt p.1 (hΦs p.2 p.1 hs)
    have hDg := HasFDerivAt.comp_hasDerivAt (f := fun σ' => Φ σ' p.2) (l := fderiv ℝ M.g)
      (l' := fderiv ℝ (fderiv ℝ M.g) (Φ p.1 p.2)) p.1 (hDgd _ (hΦU p hp)) (hΦs p.2 p.1 hs)
    have hP := hDg.clm_apply (hΦ₁s p.2 p.1 hs)
    refine ⟨(hg.clm_apply (hUs p.2 p.1 hs)).clm_apply (hUs p.2 p.1 hs), ?_⟩
    have h1 := ((hP.clm_apply (hUs p.2 p.1 hs)).add (hg.clm_apply (hU₁s p.2 p.1 hs))).clm_apply
      (hUs p.2 p.1 hs)
    have h2 := (hg.clm_apply (hUs p.2 p.1 hs)).clm_apply (hU₁s p.2 p.1 hs)
    exact h1.add h2
  have h0B : ∀ t ∈ Ioo (-δ) (τ + δ), ((0 : ℝ), t) ∈ B := fun t ht => ⟨⟨neg_lt_zero.2 hδ, hδ⟩, ht⟩
  refine ⟨δ, -δ, τ + δ, D₁, D₂, hδ, by linarith, by linarith,
    fun t ht => (hIA t (hBsub (h0B t ht)).2).1, fun t ht => ?_, fun s hs t ht => ?_,
    ?_, ?_, ?_⟩
  · have htI := (hBsub (h0B t ht)).2
    show c.symm (G t + (0 : ℝ) • Vc t + (1 - t / τ) • K₀ 0 + (t / τ) • K₁ 0) = γ t
    rw [hK00, hK10]; simp only [zero_smul, add_zero, smul_zero]
    exact c.left_inv (hIA t htI).2
  · have hp : ((s, t) : ℝ × ℝ) ∈ B := ⟨hs, ht⟩
    refine ⟨c.map_target (hin _ hp).2, ?_, ?_, (hsd _ hp).2⟩
    · rw [hvel _ hp]
      exact (hdt s t (hBsub hp).2).congr_of_eventuallyEq (hloc _ hp)
    · refine (hsd _ hp).1.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ σ' in 𝓝 s, ((σ', t) : ℝ × ℝ) ∈ B :=
        (Continuous.prodMk continuous_id continuous_const).continuousAt.preimage_mem_nhds
          (hBo.mem_nhds hp)
      filter_upwards [hev] with σ' hσ'
      exact hdens _ hσ'
  · exact (cΦ.mono hBsub).congr fun p hp => hread p hp
  · exact (cU.mono hBsub).congr fun p hp => hvel p hp
  · -- joint continuity of `D₂`
    have cg : ContinuousOn (fun q : ℝ × ℝ => M.g (Φ q.1 q.2)) B := fun q hq =>
      ContinuousAt.comp_continuousWithinAt (g := M.g) (f := fun q : ℝ × ℝ => Φ q.1 q.2) (x := q)
        (M.contDiffAt_g (hΦU q hq)).continuousAt ((cΦ.mono hBsub) q hq)
    have cDg : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ M.g (Φ q.1 q.2)) B := fun q hq =>
      ContinuousAt.comp_continuousWithinAt (g := fderiv ℝ M.g) (f := fun q : ℝ × ℝ => Φ q.1 q.2)
        (x := q) (M.contDiffOn_fderiv_g.continuousOn.continuousAt (M.isOpen_U.mem_nhds (hΦU q hq)))
        ((cΦ.mono hBsub) q hq)
    have cD2g : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (fderiv ℝ M.g) (Φ q.1 q.2)) B := fun q hq =>
      ContinuousAt.comp_continuousWithinAt (g := fderiv ℝ (fderiv ℝ M.g))
        (f := fun q : ℝ × ℝ => Φ q.1 q.2) (x := q)
        ((M.contDiffOn_fderiv_g.continuousOn_fderiv_of_isOpen M.isOpen_U le_rfl).continuousAt
          (M.isOpen_U.mem_nhds (hΦU q hq))) ((cΦ.mono hBsub) q hq)
    have cΦ₁' := cΦ₁.mono hBsub
    have cΦ₂' := cΦ₂.mono hBsub
    have cU' := cU.mono hBsub
    have cU₁' := cU₁.mono hBsub
    have cU₂' := cU₂.mono hBsub
    have cA : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ M.g (Φ q.1 q.2) (Φ₁ q.1 q.2) (U q.1 q.2) +
        M.g (Φ q.1 q.2) (U₁ q.1 q.2)) B :=
      ((cDg.clm_apply cΦ₁').clm_apply cU').add (cg.clm_apply cU₁')
    refine ⟨?_, (cA.clm_apply cU').add ((cg.clm_apply cU').clm_apply cU₁')⟩
    exact ((((((cD2g.clm_apply cΦ₁').clm_apply cΦ₁').add (cDg.clm_apply cΦ₂')).clm_apply cU').add
      ((cDg.clm_apply cΦ₁').clm_apply cU₁') |>.add (((cDg.clm_apply cΦ₁').clm_apply cU₁').add
        (cg.clm_apply cU₂'))).clm_apply cU' |>.add (cA.clm_apply cU₁')).add
      ((cA.clm_apply cU₁').add ((cg.clm_apply cU').clm_apply cU₂'))






















end SG40Spec

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.SG40Spec.__p2m_sourceProof_2c5b9a06e4cc3a6a) := @SingularityLab.Geometry.SG40Spec.__p2m_sourceProof_2c5b9a06e4cc3a6a
