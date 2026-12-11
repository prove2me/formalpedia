-- Prove2me | solution 1 for SingularityLab.Geometry.SG35Spec.head_aux
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:23:18.598004+00:00
-- url     : https://prove2.me/submissions/48ac37fa-7768-4fa0-ae52-481e7f8e431a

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
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_22.hex_93.Thm_SingularityLab_Geometry_LorentzMetricC2_ChartMapC3_riem_pullback
import Theorems.hex_05.hex_87.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_contDiffAt_radialZeta
import Theorems.hex_96.hex_f3.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rep_covDA
import Theorems.hex_e3.hex_b4.Thm_SingularityLab_Geometry_SG35Chart_exists_box
import Theorems.hex_4e.hex_26.Thm_SingularityLab_Geometry_SG35Chart_head_chart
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

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]























private theorem pref_rep {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X} {V : ℝ → E}
    {t : ℝ} (ht : γ t ∈ e.source) : pref e γ (rep e γ V) t = V t :=
  trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t)





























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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A chart geodesic on its open parameter set is `C¹` there. -/
private theorem LorentzMetricC2.IsGeodesic.contDiffOn {M : LorentzMetricC2 E} {c : ℝ → E} {K : Set ℝ}
    (h : M.IsGeodesic c K) : ContDiffOn ℝ 1 c K := by
  have hd : DifferentiableOn ℝ c K := fun t ht =>
    (h.hasDerivAt t ht).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (deriv c) K := fun t ht =>
    (h.hasDerivAt_deriv t ht).continuousAt.continuousWithinAt
  have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (f := c) (n := 0) h.isOpen).2
    ⟨hd, by simp, contDiffOn_zero.2 hc⟩
  simpa using this

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)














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





set_option maxHeartbeats 1000000 in
/-- **G12 with integrability of the head energy density** (helper for G13). -/
private theorem __p2m_sourceProof_bf9adca1162845ed (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀))
    (hV0 : V 0 = surfTan σ u₀ w) (hτ : 0 < τ) (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) :
    ∃ δ : ℝ, 0 < δ ∧ HeadConcl S σ ℓ u₀ w V τ δ ∧
      ∀ s ∈ Ioo (-δ) δ, IntervalIntegrable (fun t => S.gA (headVar S σ ℓ u₀ w V τ s)
        (vel (headVar S σ ℓ u₀ w V τ s)) (vel (headVar S σ ℓ u₀ w V τ s)) t)
        MeasureTheory.volume 0 τ := by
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
  have hK1' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (joinCorr S σ ℓ u₀ V τ)
      (deriv qc s - rep c γ V τ) s := fun s hs => by
    have h := ((hK1 s (hε₁' s hs)).2.2.1.sub_const (c (γ τ))).sub
      ((hasDerivAt_id s).smul_const (rep c γ V τ))
    exact h.congr_deriv (by simp)
  have hK1'' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun r => deriv qc r - rep c γ V τ)
      (-M.Γ (qc s) (deriv qc s) (deriv qc s)) s := fun s hs =>
    (hK1 s (hε₁' s hs)).2.2.2.sub_const _
  have hK1c : ContinuousOn (fun s => -M.Γ (qc s) (deriv qc s) (deriv qc s)) (Ioo (-ρ) ρ) := by
    have cq : ContinuousOn qc (Ioo (-ρ) ρ) := fun s hs =>
      (hK1 s (hε₁' s hs)).2.2.1.continuousAt.continuousWithinAt
    have cq' : ContinuousOn (deriv qc) (Ioo (-ρ) ρ) := fun s hs =>
      (hK1 s (hε₁' s hs)).2.2.2.continuousAt.continuousWithinAt
    have cΓ := M.contDiffOn_Γ.continuousOn.comp cq fun s hs => (hK1 s (hε₁' s hs)).2.1
    exact ((cΓ.clm_apply cq').clm_apply cq').neg
  have hK0' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (startCorr (E := E) σ u₀ w)
      (fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) w - surfTan σ u₀ w) s := fun s hs =>
    (hK0 s (hρ₀' s hs)).2.1
  have hK0'' : ∀ s ∈ Ioo (-ρ) ρ,
      HasDerivAt (fun r => fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + r • w) w - surfTan σ u₀ w)
        (fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + s • w) w w) s := fun s hs =>
    (hK0 s (hρ₀' s hs)).2.2
  have hK1z : joinCorr S σ ℓ u₀ V τ 0 = 0 := by
    simp only [joinCorr, zero_smul, sub_zero]
    rw [hq0, sub_self]
  obtain ⟨δ, hδ, hδρ, hbox, ⟨E₁, hE₁, hE₁0, hE₁'⟩, hcont⟩ := SG35Chart.head_chart M
    (G := fun t => c (γ t)) (T := deriv (fun t => c (γ t))) (V := rep c γ V)
    (V' := deriv (rep c γ V)) (K₀ := startCorr (E := E) σ u₀ w) (K₁ := joinCorr S σ ℓ u₀ V τ)
    hτ (by linarith : -η < 0) (by linarith : τ < τ + η) hρ
    (fun t ht => hGgeo.mem_U t ht) (fun t ht => hGgeo.hasDerivAt t ht)
    (fun t ht => hGgeo.hasDerivAt_deriv t ht)
    (fun t ht => ((hVc t ht).differentiableAt one_ne_zero).hasDerivAt) hV'c
    hK0' hK0'' (hK0c.mono fun s hs => hρ₀' s hs) hK1' hK1'' hK1c hK00 hK01 hK1z
    (by rw [hK1d0, sub_self])
  set Φ := SG35Chart.phi (fun t => c (γ t)) (rep c γ V) (startCorr (E := E) σ u₀ w)
    (joinCorr S σ ℓ u₀ V τ) τ with hΦdef
  set Uv := SG35Chart.uvel (deriv (fun t => c (γ t))) (deriv (rep c γ V))
    (startCorr (E := E) σ u₀ w) (joinCorr S σ ℓ u₀ V τ) τ with hUvdef
  have hdom : M.U = c.target := S.domain c hc
  have hHV : ∀ s t, headVar S σ ℓ u₀ w V τ s t = c.symm (Φ s t) := fun s t => rfl
  have hbox' : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) (τ + δ), t ∈ I ∧ Φ s t ∈ c.target :=
    fun s hs t ht => ⟨(hbox s hs t ht).1, hdom ▸ (hbox s hs t ht).2⟩
  have hdΦ : ∀ s : ℝ, ∀ t ∈ I, HasDerivAt (Φ s) (Uv s t) t := fun s t ht =>
    SG35Chart.hasDerivAt_phi_t (hGgeo.hasDerivAt t ht)
      ((hVc t ht).differentiableAt one_ne_zero).hasDerivAt
  have hTc : ∀ t ∈ I, deriv (fun r => c (γ r)) t = rep c γ (vel γ) t := fun t ht =>
    deriv_chart (hγ.curveDiffAt S (hIA t ht).1) hc (hIA t ht).2
  -- the head slices on `[0, τ]`
  have hnb : ∀ t ∈ Icc 0 τ, Ioo (-δ) (τ + δ) ∈ 𝓝 t := fun t ht =>
    Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have slice : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc 0 τ,
      headVar S σ ℓ u₀ w V τ s t ∈ c.source ∧ c (headVar S σ ℓ u₀ w V τ s t) = Φ s t ∧
      (fun r => c (headVar S σ ℓ u₀ w V τ s r)) =ᶠ[𝓝 t] Φ s ∧
      C1CurveAt (E := E) (headVar S σ ℓ u₀ w V τ s) t := fun s hs t ht => by
    have htI : t ∈ Icc (-δ) (τ + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨htI', htT⟩ := hbox' s hs t htI
    have hsrc' : headVar S σ ℓ u₀ w V τ s t ∈ c.source := by rw [hHV]; exact c.map_target htT
    have hceq : c (headVar S σ ℓ u₀ w V τ s t) = Φ s t := by rw [hHV]; exact c.right_inv htT
    have hev : (fun r => c (headVar S σ ℓ u₀ w V τ s r)) =ᶠ[𝓝 t] Φ s := by
      filter_upwards [hnb t ht] with r hr
      rw [hHV]
      exact c.right_inv (hbox' s hs r (Ioo_subset_Icc_self hr)).2
    have hΦc : ContinuousAt (Φ s) t := (hdΦ s t htI').continuousAt
    refine ⟨hsrc', hceq, hev, ?_, ?_⟩
    · have hsymm : ContinuousAt c.symm (Φ s t) := c.continuousAt_symm htT
      exact hsymm.comp hΦc
    · set p := chartAt E (headVar S σ ℓ u₀ w V τ s t)
      have hy : Φ s t ∈ (transition c p).source := by
        rw [← hceq]; exact mem_transition_source hsrc' (mem_chart_source E _)
      have hT : ContDiffAt ℝ 1 (transition c p) (Φ s t) :=
        (transition_contDiffAt hc (chart_mem_atlas E _) hy).of_le (by norm_cast)
      have hG1 : ContDiffAt ℝ 1 (fun r => c (γ r)) t :=
        hGgeo.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds htI')
      have hΦ1 : ContDiffAt ℝ 1 (Φ s) t := by
        have hfun : Φ s = fun r => c (γ r) + s • rep c γ V r +
            (1 - r / τ) • startCorr (E := E) σ u₀ w s + (r / τ) • joinCorr S σ ℓ u₀ V τ s := rfl
        rw [hfun]
        exact ((hG1.add ((hVc t htI').const_smul s)).add
          ((contDiffAt_const.sub (contDiffAt_id.div_const τ)).smul contDiffAt_const)).add
          ((contDiffAt_id.div_const τ).smul contDiffAt_const)
      exact hT.comp t hΦ1
  have hΦ0 : ∀ t, Φ 0 t = c (γ t) := fun t => by
    simp only [hΦdef, SG35Chart.phi, hK00, hK1z, zero_smul, smul_zero, add_zero]
  have hEqOn : ∀ r ∈ Icc (-δ) δ, EqOn (fun t => S.gA (headVar S σ ℓ u₀ w V τ r)
      (vel (headVar S σ ℓ u₀ w V τ r)) (vel (headVar S σ ℓ u₀ w V τ r)) t)
      (fun t => M.g (Φ r t) (Uv r t) (Uv r t)) (Icc 0 τ) := fun r hr t ht => by
    obtain ⟨hsr, hce, hev, hC1⟩ := slice r hr t ht
    have hcd : CurveDiffAt (E := E) (headVar S σ ℓ u₀ w V τ r) t :=
      ⟨hC1.1, hC1.2.differentiableAt one_ne_zero⟩
    have hrep : rep c (headVar S σ ℓ u₀ w V τ r) (vel (headVar S σ ℓ u₀ w V τ r)) t =
        Uv r t := by
      rw [← deriv_chart hcd hc hsr, hev.deriv_eq]
      have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hdΦ r t htI).deriv
    show S.gA _ _ _ t = _
    rw [S.gA_chart hc hsr, hce, hrep]
  refine ⟨δ, hδ, ⟨fun s hs => ⟨?_, ?_, fun t ht => (slice s (Ioo_subset_Icc_self hs) t ht).2.2.2⟩,
    fun t ht => ⟨?_, ?_⟩, E₁, fun s hs => ?_, ?_, ?_⟩, fun s hs => ?_⟩
  · -- start on the surface
    have hs₀ : s ∈ Ioo (-ρ₀) ρ₀ := hρ₀' s ⟨by linarith [hs.1, hδρ], by linarith [hs.2, hδρ]⟩
    have h : Φ s 0 = c (σ (u₀ + s • w)) := by
      simp only [hΦdef, SG35Chart.phi, startCorr, zero_div, sub_zero, one_smul, zero_smul,
        add_zero]
      have hγ0' : γ 0 = σ u₀ := hγ0
      rw [rep_zero_normal, hV0, hγ0']
      simp only [surfRead]
      abel
    rw [hHV, h]
    exact c.left_inv (hK0 s hs₀).1
  · -- junction with the radial piece
    have hs₁ : s ∈ Ioo (-ε₁) ε₁ := hε₁' s ⟨by linarith [hs.1, hδρ], by linarith [hs.2, hδρ]⟩
    have h : Φ s τ = c (S.radialVar γ V s τ) := by
      simp only [hΦdef, SG35Chart.phi, joinCorr, div_self hτ.ne', sub_self, zero_smul, one_smul]
      abel
    rw [hHV, h]
    exact c.left_inv (hK1 s hs₁).1
  · -- central slice
    rw [hHV, hΦ0]; exact c.left_inv (hsrc t ht)
  · -- variation field
    have hc0 : headVar S σ ℓ u₀ w V τ 0 t = γ t := by rw [hHV, hΦ0]; exact c.left_inv (hsrc t ht)
    have hds : HasDerivAt (fun r => Φ r t) (rep c γ V t) 0 := by
      have h0ρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
      have h := (((hasDerivAt_id (0 : ℝ)).smul_const (rep c γ V t)).const_add (c (γ t))).add
        ((hK0' 0 h0ρ).const_smul (1 - t / τ)) |>.add ((hK1' 0 h0ρ).const_smul (t / τ))
      refine h.congr_deriv ?_
      rw [hK01, hK1d0, sub_self]
      simp
    have hy : Φ 0 t ∈ (transition c (chartAt E (γ t))).source := by
      rw [hΦ0]; exact mem_transition_source (hsrc t ht) (mem_chart_source E _)
    have htr := ((transition_contDiffAt hc (chart_mem_atlas E (γ t)) hy).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hds
    show deriv (fun r => chartAt E (headVar S σ ℓ u₀ w V τ 0 t)
      (headVar S σ ℓ u₀ w V τ r t)) 0 = V t
    rw [hc0]
    have : (fun r => chartAt E (γ t) (headVar S σ ℓ u₀ w V τ r t)) =
        fun r => transition c (chartAt E (γ t)) (Φ r t) := rfl
    have htr' : HasDerivAt (fun r => transition c (chartAt E (γ t)) (Φ r t))
        (fderiv ℝ (transition c (chartAt E (γ t))) (Φ 0 t) (rep c γ V t)) 0 := htr
    rw [this, htr'.deriv, hΦ0]
    exact pref_rep hc (hsrc t ht)
  · -- energy derivative
    have hEq : ∀ r ∈ Ioo (-δ) δ, S.curveEnergyC2 (headVar S σ ℓ u₀ w V τ r) 0 τ =
        (1 / 2) * ∫ t in (0 : ℝ)..τ, M.g (Φ r t) (Uv r t) (Uv r t) := fun r hr => by
      simp only [LorentzSpacetimeC2.curveEnergyC2]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hτ.le] at ht
      exact hEqOn r (Ioo_subset_Icc_self hr) ht
    have hev : (fun r => S.curveEnergyC2 (headVar S σ ℓ u₀ w V τ r) 0 τ) =ᶠ[𝓝 s]
        fun r => (1 / 2) * ∫ t in (0 : ℝ)..τ, M.g (Φ r t) (Uv r t) (Uv r t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact hEq r hr
    exact (hE₁ s hs).congr_of_eventuallyEq hev
  · -- first variation value
    rw [hE₁0, S.gA_chart hc (hsrc τ ⟨hτ.le, le_rfl⟩), S.gA_chart hc (hsrc 0 ⟨le_rfl, hτ.le⟩),
      hTc τ ⟨by linarith, by linarith⟩, hTc 0 ⟨by linarith, by linarith⟩]
  · -- second variation value
    have hγ0' : γ 0 = σ u₀ := hγ0
    have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    have hqc0 : qc 0 = c (γ τ) := by simp only [hqcdef]; rw [hq0]
    have hBτ : M.g (c (γ τ)) (-M.Γ (qc 0) (deriv qc 0) (deriv qc 0) +
        M.Γ (c (γ τ)) (rep c γ V τ) (rep c γ V τ)) (deriv (fun t => c (γ t)) τ) = 0 := by
      rw [hqc0, hK1d0, neg_add_cancel, map_zero, zero_apply]
    have hT0 : deriv (fun t => c (γ t)) 0 = ℓ u₀ := by
      rw [hTc 0 h0I, rep_zero_normal, hv0]
    have hB0 : M.g (c (γ 0)) (fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + (0 : ℝ) • w) w w +
        M.Γ (c (γ 0)) (rep c γ V 0) (rep c γ V 0)) (deriv (fun t => c (γ t)) 0) =
        nullSecondFF S σ ℓ u₀ w w := by
      rw [hT0, rep_zero_normal, hV0, hγ0', zero_smul, add_zero]
      unfold nullSecondFF gBase
      exact M.symm (S.met_mem_U (σ u₀)) _ _
    have hint : (∫ t in (0 : ℝ)..τ,
        (M.g (c (γ t)) (deriv (rep c γ V) t + M.Γ (c (γ t)) (deriv (fun t => c (γ t)) t)
          (rep c γ V t)) (deriv (rep c γ V) t + M.Γ (c (γ t)) (deriv (fun t => c (γ t)) t)
          (rep c γ V t)) - M.g (c (γ t)) (M.riem (c (γ t)) (rep c γ V t)
            (deriv (fun t => c (γ t)) t) (deriv (fun t => c (γ t)) t)) (rep c γ V t))) =
        S.indexForm γ V 0 τ := by
      unfold LorentzSpacetimeC2.indexForm
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hτ.le] at ht
      have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [LorentzSpacetimeC2.indexDensity]
      rw [S.gA_chart hc (hsrc t ht), S.gA_chart hc (hsrc t ht),
        S.rep_covDA (hγ.curveDiffAt S (hIA t htI).1) (hV.alongDiffAt (hIA t htI).1) hc (hsrc t ht),
        S.riemA_chart hc (hsrc t ht), ← hTc t htI]
      rfl
    refine hE₁'.congr_deriv ?_
    rw [hint, hBτ, hB0]
    ring
  · -- integrability of the head energy density
    have hr := Ioo_subset_Icc_self hs
    exact ((hcont s hr).congr (hEqOn s hr)).intervalIntegrable_of_Icc hτ.le



end SG35Spec

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.SG35Spec.__p2m_sourceProof_bf9adca1162845ed) := @SingularityLab.Geometry.SG35Spec.__p2m_sourceProof_bf9adca1162845ed
